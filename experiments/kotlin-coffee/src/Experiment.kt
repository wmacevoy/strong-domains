/*
  The experiment: one seeded stream of commands, answered three ways.

    events    the restrictive style: commands and events as objects, immutable aggregates (events/)
    strong    co-located: values and borrows across the ABI, the caller's buffer reused (strong/)
    edge      both forms, one domain: the events protocol served by the strong domain (edge/)

  First every answer of the three is compared (conformance: they must agree, command by command).
  Then each is run again and measured: bytes the thread allocated, and time, per command. The
  allocation count is the JVM's own (ThreadMXBean); the times are a rough median, not a benchmark
  harness, and are reported, never asserted.

  Usage: ExperimentKt [seed] [commands]
*/
import events.Command
import events.Event
import java.lang.management.ManagementFactory
import kotlin.random.Random

private val PRICES = intArrayOf(150, 175, 200, 125)
private val MX = ManagementFactory.getThreadMXBean() as com.sun.management.ThreadMXBean

/* Bytes allocated by each kind of command, when a probe is given (a separate run: the reading costs time). */
private class Probe(val bytes: LongArray = LongArray(11), var last: Long = MX.currentThreadAllocatedBytes) {
    fun after(op: Int) { val b = MX.currentThreadAllocatedBytes; bytes[op] += b - last; last = MX.currentThreadAllocatedBytes }
}

/* The commands, three ints each: what, a, b. Made before any run, so no run pays for them. */
class Stream(val ops: IntArray, val n: Int, val src: IntArray)

fun stream(seed: Long, n: Int): Stream {
    val r = Random(seed)
    val ops = IntArray(3 * n)
    val src = IntArray(1 shl 18) { it * 2 + 1 }  // a long run of tickets the caller owns
    var clock = 0
    for (k in 0 until n) {
        var a = 0
        var b = 0
        val p = r.nextInt(100)
        val op = when {
            p < 25 -> { a = if (r.nextInt(5) > 0) intArrayOf(5, 10, 25, 100).random(r) else r.nextInt(-50, 150); 0 }
            p < 45 -> { a = r.nextInt(-1, 5); 1 }
            p < 50 -> 2
            p < 58 -> { a = r.nextInt(-1, 5); b = r.nextInt(-2, 12); 3 }
            p < 66 -> { a = r.nextInt(-100, 1200); 4 }
            p < 70 -> 5
            p < 82 -> { clock += 2; a = clock + r.nextInt(-3, 3); 6 }
            p < 90 -> 7
            p < 94 -> {
                a = minOf(src.size - 41, maxOf(0, clock / 2 + r.nextInt(-3, 4)))
                b = r.nextInt(0, 41)
                if (b > 0) clock = maxOf(clock, src[a + b - 1])
                8
            }
            p < 97 -> { a = r.nextInt(0, 21); 9 }
            else -> { a = r.nextInt(-2, 21); b = r.nextInt(0, 21); 10 }   // serve up to a, into room for b
        }
        ops[3 * k] = op; ops[3 * k + 1] = a; ops[3 * k + 2] = b
    }
    return Stream(ops, n, src)
}

/* Status as two numbers: the credit, and the water and the pods folded into one. */
private fun fold(level: Int, p0: Int, p1: Int, p2: Int, p3: Int) = level + 10_000 * (p0 + 11 * p1 + 121 * p2 + 1331 * p3)

private fun runStrong(s: Stream, out: IntArray, probe: Probe? = null) {
    val m = strong.Machine()
    val line = strong.Line()
    val buf = IntArray(strong.Line.MOST)    // the caller's own window, lent again at every serveInto
    val em = trusted.ArrayEmplacer(buf)      // and an emplacer onto it, made once, lent again at every serveTo
    val ops = s.ops
    for (k in 0 until s.n) {
        val a = ops[3 * k + 1]
        val b = ops[3 * k + 2]
        var x: Int
        var y = 0
        when (ops[3 * k]) {
            0 -> { x = if (m.insert(a)) 1 else 0; y = m.balance }
            1 -> if (a !in 0..3) x = 4 else { x = m.buy(a, PRICES[a]); if (x == 0) y = m.takeChange() }
            2 -> x = m.refund()
            3 -> { x = if (m.restock(a, b)) 1 else 0; y = m.podsIn(a) }
            4 -> { m.fill(a); x = m.level }
            5 -> { x = m.balance; y = fold(m.level, m.podsIn(0), m.podsIn(1), m.podsIn(2), m.podsIn(3)) }
            6 -> { x = if (line.add(a)) 1 else 0; y = line.size }
            7 -> { x = line.serve(); y = line.size }
            8 -> { x = line.addAll(s.src, a, a + b); y = line.size }       // lent to read: no copy
            9 -> { x = line.serveInto(buf, 0, a); for (i in 0 until x) y += buf[i] }   // a window lent to write
            else -> { em.reset(0, b); x = line.serveTo(em, a); for (i in 0 until x) y += buf[i] }   // an emplacer lent
        }
        out[2 * k] = x; out[2 * k + 1] = y
        probe?.after(ops[3 * k])
    }
}

private fun runEvents(s: Stream, out: IntArray, probe: Probe? = null) {
    var m = events.Machine()
    val ops = s.ops
    for (k in 0 until s.n) {
        val a = ops[3 * k + 1]
        val b = ops[3 * k + 2]
        var x = 0
        var y = 0
        fun apply(c: Command): List<Event> { val es = m.decide(c); for (e in es) m = m.evolve(e); return es }
        when (ops[3 * k]) {
            0 -> { x = if (apply(Command.Insert(a))[0] is Event.CoinAccepted) 1 else 0; y = m.balance }
            1 -> if (a !in 0..3) x = 4 else when (val e = apply(Command.Buy(a, PRICES[a]))[0]) {
                is Event.DrinkSold -> { val (next, c) = m.takeChange(); m = next; y = c }
                is Event.SaleRefused -> x = e.reason
                else -> error("buy gave $e")
            }
            2 -> x = (apply(Command.Refund)[0] as Event.Refunded).amount
            3 -> { x = if (apply(Command.Restock(a, b))[0] is Event.Restocked) 1 else 0; y = m.podsIn(a) }
            4 -> { apply(Command.Fill(a)); x = m.level }
            5 -> { x = m.balance; y = fold(m.level, m.podsIn(0), m.podsIn(1), m.podsIn(2), m.podsIn(3)) }
            6 -> { x = if (apply(Command.AddTicket(a))[0] is Event.TicketAdded) 1 else 0; y = m.tickets.size }
            7 -> { x = (apply(Command.Serve)[0] as Event.Served).ticket; y = m.tickets.size }
            8 -> { x = apply(Command.AddTickets(s.src.slice(a until a + b))).size; y = m.tickets.size }
            9 -> { val t = (apply(Command.ServeMany(a))[0] as Event.ServedMany).tickets; x = t.size; y = t.sum() }
            else -> { val t = (apply(Command.ServeMany(minOf(a, b)))[0] as Event.ServedMany).tickets; x = t.size; y = t.sum() }
        }
        out[2 * k] = x; out[2 * k + 1] = y
        probe?.after(ops[3 * k])
    }
}

private fun runEdge(s: Stream, out: IntArray, probe: Probe? = null) {
    val m = strong.Machine()
    val line = strong.Line()
    val end = edge.Endpoint(m, line)
    val ops = s.ops
    for (k in 0 until s.n) {
        val a = ops[3 * k + 1]
        val b = ops[3 * k + 2]
        var x = 0
        var y = 0
        when (ops[3 * k]) {
            0 -> { x = if (end.handle(Command.Insert(a))[0] is Event.CoinAccepted) 1 else 0; y = m.balance }
            1 -> if (a !in 0..3) x = 4 else when (val e = end.handle(Command.Buy(a, PRICES[a]))[0]) {
                is Event.DrinkSold -> y = e.change
                is Event.SaleRefused -> x = e.reason
                else -> error("buy gave $e")
            }
            2 -> x = (end.handle(Command.Refund)[0] as Event.Refunded).amount
            3 -> { x = if (end.handle(Command.Restock(a, b))[0] is Event.Restocked) 1 else 0; y = m.podsIn(a) }
            4 -> { end.handle(Command.Fill(a)); x = m.level }
            5 -> { x = m.balance; y = fold(m.level, m.podsIn(0), m.podsIn(1), m.podsIn(2), m.podsIn(3)) }
            6 -> { x = if (end.handle(Command.AddTicket(a))[0] is Event.TicketAdded) 1 else 0; y = line.size }
            7 -> { x = (end.handle(Command.Serve)[0] as Event.Served).ticket; y = line.size }
            8 -> { x = end.handle(Command.AddTickets(s.src.slice(a until a + b))).size; y = line.size }
            9 -> { val t = (end.handle(Command.ServeMany(a))[0] as Event.ServedMany).tickets; x = t.size; y = t.sum() }
            else -> { val t = (end.handle(Command.ServeMany(minOf(a, b)))[0] as Event.ServedMany).tickets; x = t.size; y = t.sum() }
        }
        out[2 * k] = x; out[2 * k + 1] = y
        probe?.after(ops[3 * k])
    }
}

fun main(args: Array<String>) {
    val seed = args.getOrNull(0)?.toLong() ?: 20261213L
    val n = args.getOrNull(1)?.toInt() ?: 200_000
    val s = stream(seed, n)
    val styles: List<Pair<String, (Stream, IntArray, Probe?) -> Unit>> =
        listOf("events" to ::runEvents, "strong" to ::runStrong, "edge" to ::runEdge)

    val answers = styles.map { (_, run) -> IntArray(2 * n).also { run(s, it, null) } }
    for ((i, ans) in answers.withIndex()) {
        val k = (0 until 2 * n).firstOrNull { ans[it] != answers[0][it] }
        if (k != null) {
            println("conformance: FAIL: ${styles[i].first} differs from events at command ${k / 2} " +
                "(op ${s.ops[3 * (k / 2)]}, ${s.ops[3 * (k / 2) + 1]}, ${s.ops[3 * (k / 2) + 2]}): " +
                "${ans[k - k % 2]},${ans[k - k % 2 + 1]} vs ${answers[0][k - k % 2]},${answers[0][k - k % 2 + 1]}")
            kotlin.system.exitProcess(1)
        }
    }
    val counts = IntArray(11).also { c -> for (k in 0 until n) c[s.ops[3 * k]]++ }
    println("conformance: PASS: $n commands, seed $seed, the three styles answer alike")
    println("  commands by kind (coin buy refund restock fill status add serve addAll serveInto serveTo): ${counts.joinToString(" ")}")

    val out = IntArray(2 * n)
    println("%-8s %14s %12s".format("style", "bytes/command", "ns/command"))
    for ((name, run) in styles) {
        repeat(5) { run(s, out, null) }   // warm: let the JIT compile it
        val bytes = LongArray(7)
        val nanos = LongArray(7)
        for (i in 0 until 7) {
            val b0 = MX.currentThreadAllocatedBytes
            val t0 = System.nanoTime()
            run(s, out, null)
            nanos[i] = System.nanoTime() - t0
            bytes[i] = MX.currentThreadAllocatedBytes - b0
        }
        bytes.sort(); nanos.sort()
        println("%-8s %14.1f %12.1f".format(name, bytes[3].toDouble() / n, nanos[3].toDouble() / n))
    }

    println("bytes/command, by kind (warm):")
    println("%-8s".format("") + listOf("coin", "buy", "refund", "restock", "fill", "status", "add", "serve", "addAll", "serveIn", "serveTo").joinToString("") { "%9s".format(it) })
    for ((name, run) in styles) {
        val probe = Probe()
        run(s, out, probe)
        println("%-8s".format(name) + (0 until 11).joinToString("") { "%9.1f".format(probe.bytes[it].toDouble() / counts[it]) })
    }
}
