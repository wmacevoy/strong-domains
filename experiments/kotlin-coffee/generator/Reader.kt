/*
  The reader: Kotlin read as its compiler reads it (the PSI of the kotlin-compiler.jar that kotlinc
  runs), into plain data, as JSON on stdout. It reports what is there and decides nothing: which
  method is a query, how a parameter is lent, what is owed, are decided after it (owed.py). That is
  the C++ prover's one boundary: what was read, as data.

  It parses; it does not resolve. A name is the text of the name, not what it refers to.

  Usage: ReaderKt --domains FILE... --trusted FILE... --claims FILE...
*/
package reader

import com.intellij.openapi.util.Disposer
import com.intellij.psi.PsiElement
import com.intellij.psi.util.PsiTreeUtil
import java.io.File
import org.jetbrains.kotlin.cli.extensionsStorage
import org.jetbrains.kotlin.cli.jvm.compiler.EnvironmentConfigFiles
import org.jetbrains.kotlin.cli.jvm.compiler.KotlinCoreEnvironment
import org.jetbrains.kotlin.compiler.plugin.CompilerPluginRegistrar
import org.jetbrains.kotlin.config.CommonConfigurationKeys
import org.jetbrains.kotlin.config.CompilerConfiguration
import org.jetbrains.kotlin.config.KotlinCompilerVersion
import org.jetbrains.kotlin.lexer.KtTokens
import org.jetbrains.kotlin.psi.*

private val ASSIGNMENTS = setOf(KtTokens.EQ, KtTokens.PLUSEQ, KtTokens.MINUSEQ, KtTokens.MULTEQ, KtTokens.DIVEQ, KtTokens.PERCEQ)

/* The name at the root of what an assignment or a call is on: `count[slot]` and `count` give
   count; `this.x` gives x; `credit.balance` gives credit. Null for anything else. */
private fun root(e: KtExpression?): String? = when (e) {
    is KtNameReferenceExpression -> e.getReferencedName()
    is KtArrayAccessExpression -> root(e.arrayExpression)
    is KtParenthesizedExpression -> root(e.expression)
    is KtDotQualifiedExpression ->
        if (e.receiverExpression is KtThisExpression) root(e.selectorExpression) else root(e.receiverExpression)
    else -> null
}

private fun visibility(o: KtModifierListOwner): String = when {
    o.hasModifier(KtTokens.PRIVATE_KEYWORD) -> "private"
    o.hasModifier(KtTokens.PROTECTED_KEYWORD) -> "protected"
    o.hasModifier(KtTokens.INTERNAL_KEYWORD) -> "internal"
    else -> "public"
}

/* An integer literal, with the minus before it if there is one. */
private fun literals(e: PsiElement): List<Long> =
    PsiTreeUtil.findChildrenOfType(e, KtConstantExpression::class.java).mapNotNull { c ->
        val v = c.text.replace("_", "").removeSuffix("L").let {
            if (it.startsWith("0x")) it.drop(2).toLongOrNull(16) else it.toLongOrNull()
        } ?: return@mapNotNull null
        val p = c.parent
        if (p is KtPrefixExpression && p.operationToken == KtTokens.MINUS) -v else v
    }

/* Every element of a kind in e, e itself among them (PsiTreeUtil leaves it out). */
private fun <T : PsiElement> every(e: PsiElement, c: Class<T>): List<T> =
    (if (c.isInstance(e)) listOf(c.cast(e)) else emptyList()) + PsiTreeUtil.findChildrenOfType(e, c)

private fun names(e: PsiElement): List<String> =
    (PsiTreeUtil.findChildrenOfType(e, KtNameReferenceExpression::class.java).map { it.getReferencedName() } +
     PsiTreeUtil.findChildrenOfType(e, KtUserType::class.java).mapNotNull { it.referencedName }).distinct().sorted()

/* What a body does, as found in its text: what it assigns, what it calls and on what, how each
   parameter is used, and the locals it declares. */
private fun body(e: PsiElement?, params: List<String>): Map<String, Any?> {
    if (e == null) return mapOf("present" to false)
    val locals = every(e, KtProperty::class.java).map { it.name } +
        every(e, KtParameter::class.java).map { it.name } +   // for-loop and lambda parameters
        (if (every(e, KtLambdaExpression::class.java).isNotEmpty()) listOf("it") else emptyList())
    val assigns = ArrayList<String?>()
    every(e, KtBinaryExpression::class.java).forEach {
        if (it.operationToken in ASSIGNMENTS) assigns += root(it.left)
    }
    every(e, KtUnaryExpression::class.java).forEach {
        if (it.operationToken == KtTokens.PLUSPLUS || it.operationToken == KtTokens.MINUSMINUS) assigns += root(it.baseExpression)
    }
    val calls = ArrayList<Map<String, Any?>>()
    every(e, KtCallExpression::class.java).forEach { c ->
        val q = c.parent as? KtDotQualifiedExpression
        val receiver = if (q != null && q.selectorExpression == c) q.receiverExpression else null
        calls += mapOf("name" to c.calleeExpression?.text, "on" to receiver?.let { root(it) ?: it.text })
    }
    every(e, KtBinaryExpression::class.java).forEach {   // infix: `1 until size`
        if (it.operationToken == KtTokens.IDENTIFIER) calls += mapOf("name" to it.operationReference.getReferencedName(), "on" to root(it.left))
    }
    every(e, KtDotQualifiedExpression::class.java).forEach { q ->   // a property read through a name
        val s = q.selectorExpression
        if (s is KtNameReferenceExpression && q.receiverExpression !is KtThisExpression)
            calls += mapOf("name" to s.getReferencedName(), "on" to root(q.receiverExpression), "property" to true)
    }
    val uses = params.associateWith { ArrayList<String>() }
    every(e, KtNameReferenceExpression::class.java).forEach { r ->
        val list = uses[r.getReferencedName()] ?: return@forEach
        val p = r.parent
        list += when {
            p is KtArrayAccessExpression && p.arrayExpression == r -> {
                val up = p.parent
                val written = (up is KtBinaryExpression && up.operationToken in ASSIGNMENTS && up.left == p) ||
                    (up is KtUnaryExpression && (up.operationToken == KtTokens.PLUSPLUS || up.operationToken == KtTokens.MINUSMINUS))
                if (written) "index-write" else "index-read"
            }
            p is KtDotQualifiedExpression && p.receiverExpression == r -> {
                val s = p.selectorExpression
                "member:" + (if (s is KtCallExpression) s.calleeExpression?.text else s?.text)
            }
            p is KtValueArgument -> {
                val call = PsiTreeUtil.getParentOfType(p, KtCallExpression::class.java)
                "argument:" + call?.calleeExpression?.text
            }
            else -> "other"
        }
    }
    return mapOf("present" to true, "locals" to locals.distinct(), "assigns" to assigns.distinct(),
                 "calls" to calls.distinct(), "uses" to uses)
}

private fun function(f: KtNamedFunction): Map<String, Any?> {
    val params = f.valueParameters.map { listOf(it.name, it.typeReference?.text, it.hasDefaultValue()) }
    return mapOf("member" to "fun", "name" to f.name, "visibility" to visibility(f),
        "override" to f.hasModifier(KtTokens.OVERRIDE_KEYWORD), "suspend" to f.hasModifier(KtTokens.SUSPEND_KEYWORD),
        "params" to params, "result" to f.typeReference?.text, "expressionBody" to !f.hasBlockBody(),
        "body" to body(f.bodyExpression, f.valueParameters.mapNotNull { it.name }))
}

private fun property(p: KtProperty, companion: Boolean): Map<String, Any?> = mapOf(
    "member" to (if (p.isVar) "var" else "val"), "name" to p.name, "visibility" to visibility(p),
    "override" to p.hasModifier(KtTokens.OVERRIDE_KEYWORD), "const" to p.hasModifier(KtTokens.CONST_KEYWORD),
    "companion" to companion, "type" to p.typeReference?.text, "initializer" to p.initializer?.text,
    "setter" to (p.setter?.let { visibility(it) } ?: if (p.isVar) visibility(p) else null),
    "getter" to body(p.getter?.bodyExpression, emptyList()))

private fun declaration(d: KtDeclaration): Map<String, Any?> {
    val common = mapOf("name" to d.name, "text" to d.text, "line" to d.containingFile.text.substring(0, d.textOffset).count { it == '\n' } + 1, "names" to names(d), "literals" to literals(d))
    return common + when (d) {
        is KtClass -> mapOf(
            "kind" to (if (d.isInterface()) "interface" else "class"),
            "modifiers" to (d.modifierList?.text ?: ""),
            "supertypes" to d.superTypeListEntries.map { it.text },
            "constructor" to d.primaryConstructorParameters.map { listOf(it.name, it.typeReference?.text, it.hasDefaultValue()) },
            "secondaryConstructors" to d.secondaryConstructors.size,
            "initializers" to d.getAnonymousInitializers().size,
            "members" to d.declarations.flatMap { m ->
                when (m) {
                    is KtNamedFunction -> listOf(function(m))
                    is KtProperty -> listOf(property(m, false))
                    is KtObjectDeclaration ->
                        if (m.isCompanion()) m.declarations.filterIsInstance<KtProperty>().map { property(it, true) }
                        else listOf(mapOf("member" to "object", "name" to m.name))
                    else -> listOf(mapOf("member" to m.javaClass.simpleName, "name" to m.name))
                }
            })
        is KtNamedFunction -> mapOf("kind" to "function") + function(d)
        else -> mapOf("kind" to "other: " + d.javaClass.simpleName)
    }
}

/* The claims files: each `fun claimsOfX()`, and each claim("…") in it with its holds(…) counted. */
private fun claims(f: KtFile): Map<String, Any?> = mapOf(
    "text" to f.text, "names" to names(f), "literals" to literals(f),
    "functions" to f.declarations.filterIsInstance<KtNamedFunction>().map { it.name },
    "claims" to PsiTreeUtil.findChildrenOfType(f, KtCallExpression::class.java)
        .filter { it.calleeExpression?.text == "claim" }
        .map { c ->
            mapOf("name" to (c.valueArguments.firstOrNull()?.getArgumentExpression() as? KtStringTemplateExpression)?.entries?.joinToString("") { it.text },
                  "holds" to PsiTreeUtil.findChildrenOfType(c, KtCallExpression::class.java).count { it.calleeExpression?.text == "holds" })
        })

private fun json(v: Any?): String = when (v) {
    null -> "null"
    is String -> "\"" + v.flatMap { ch ->
        when (ch) { '"' -> "\\\"".toList(); '\\' -> "\\\\".toList(); '\n' -> "\\n".toList(); '\t' -> "\\t".toList()
                    else -> if (ch < ' ') "\\u%04x".format(ch.code).toList() else listOf(ch) } }.joinToString("") + "\""
    is Number, is Boolean -> v.toString()
    is Map<*, *> -> v.entries.joinToString(",", "{", "}") { json(it.key.toString()) + ":" + json(it.value) }
    is List<*> -> v.joinToString(",", "[", "]") { json(it) }
    else -> json(v.toString())
}

@OptIn(CompilerConfiguration.Internals::class, org.jetbrains.kotlin.compiler.plugin.ExperimentalCompilerApi::class,
       org.jetbrains.kotlin.CoreEnvironmentDeprecation::class)
fun main(args: Array<String>) {
    val disposable = Disposer.newDisposable()
    val conf = CompilerConfiguration()
    conf.put(CommonConfigurationKeys.MODULE_NAME, "reader")
    conf.extensionsStorage = CompilerPluginRegistrar.ExtensionStorage()
    val factory = KtPsiFactory(KotlinCoreEnvironment.createForProduction(disposable, conf, EnvironmentConfigFiles.JVM_CONFIG_FILES).project)
    var role = ""
    val out = linkedMapOf<String, Any?>(
        "toolchain" to mapOf("kotlin" to KotlinCompilerVersion.VERSION, "java" to Runtime.version().toString()),
        "domains" to ArrayList<Any?>(), "trusted" to ArrayList<Any?>(), "claims" to ArrayList<Any?>())
    for (a in args) {
        if (a.startsWith("--")) { role = a.removePrefix("--"); continue }
        val file = factory.createFile(File(a).name, File(a).readText())
        @Suppress("UNCHECKED_CAST")
        val list = out[role] as ArrayList<Any?>
        if (role == "claims") list += mapOf("file" to File(a).name) + claims(file)
        else file.declarations.forEach { list += mapOf("file" to File(a).name) + declaration(it) }
    }
    println(json(out))
    Disposer.dispose(disposable)
}
