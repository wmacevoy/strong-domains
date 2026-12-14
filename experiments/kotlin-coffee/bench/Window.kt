// Trusted windows: what Strong::subarray is to the C++, in Kotlin. The classes are private, so a
// domain can name only the interfaces: no `is`/`as` to anything wider than what it was lent.
import java.lang.management.ManagementFactory

interface IntReading { val size: Int; operator fun get(i: Int): Int }
interface IntWindow : IntReading { operator fun set(i: Int, v: Int); fun sub(from: Int, n: Int): IntWindow; fun reading(): IntReading }

private class ArrayWindow(private val a: IntArray, private val from: Int, override val size: Int) : IntWindow {
    override fun get(i: Int): Int { if (i < 0 || i >= size) throw IndexOutOfBoundsException(); return a[from + i] }
    override fun set(i: Int, v: Int) { if (i < 0 || i >= size) throw IndexOutOfBoundsException(); a[from + i] = v }
    override fun sub(from: Int, n: Int): IntWindow { if (from < 0 || n < 0 || n > size - from) throw IndexOutOfBoundsException(); return ArrayWindow(a, this.from + from, n) }
    override fun reading(): IntReading = ArrayReading(a, from, size)   // not a window: no cast gives back writing
}
private class ArrayReading(private val a: IntArray, private val from: Int, override val size: Int) : IntReading {
    override fun get(i: Int): Int { if (i < 0 || i >= size) throw IndexOutOfBoundsException(); return a[from + i] }
}
fun lend(a: IntArray): IntWindow = ArrayWindow(a, 0, a.size)

// 1. the triple: the callee holds the whole array; the frame is a claim to prove
fun quickTriple(a: IntArray, lo: Int, n: Int) {
    if (n < 2) return
    val pivot = a[lo + n - 1]; var store = 0
    for (i in 0 until n - 1) if (a[lo + i] < pivot) { val t = a[lo + i]; a[lo + i] = a[lo + store]; a[lo + store] = t; store++ }
    val t = a[lo + store]; a[lo + store] = a[lo + n - 1]; a[lo + n - 1] = t
    quickTriple(a, lo, store); quickTriple(a, lo + store + 1, n - store - 1)
}
// 2. the window: each call lent its side alone; the frame by construction
fun quickWindow(w: IntWindow) {
    val n = w.size
    if (n < 2) return
    val pivot = w[n - 1]; var store = 0
    for (i in 0 until n - 1) if (w[i] < pivot) { val t = w[i]; w[i] = w[store]; w[store] = t; store++ }
    val t = w[store]; w[store] = w[n - 1]; w[n - 1] = t
    quickWindow(w.sub(0, store)); quickWindow(w.sub(store + 1, n - store - 1))
}
fun sumArray(a: IntArray): Long { var s = 0L; for (x in a) s += x; return s }
fun sumReading(r: IntReading): Long { var s = 0L; for (i in 0 until r.size) s += r[i]; return s }

fun main() {
    val mx = ManagementFactory.getThreadMXBean() as com.sun.management.ThreadMXBean
    val n = 1_000_000
    val seed = java.util.SplittableRandom(20261213)
    val input = IntArray(n) { seed.nextInt() }
    fun measure(name: String, body: (IntArray) -> Long) {
        val work = IntArray(n); var sink = 0L
        repeat(8) { input.copyInto(work); sink += body(work) }
        val ns = LongArray(9); val bytes = LongArray(9)
        for (r in 0 until 9) { input.copyInto(work); val b0 = mx.currentThreadAllocatedBytes; val t0 = System.nanoTime(); sink += body(work); ns[r] = System.nanoTime() - t0; bytes[r] = mx.currentThreadAllocatedBytes - b0 }
        ns.sort(); bytes.sort()
        println("%-22s %10.2f ms %14d bytes   (%d)".format(name, ns[4] / 1e6, bytes[4], sink and 1))
    }
    measure("quick, triple") { quickTriple(it, 0, it.size); it[0].toLong() }
    measure("quick, window+sub") { quickWindow(lend(it)); it[0].toLong() }
    val sorted = input.copyOf().also { quickWindow(lend(it)) }
    val check = input.copyOf().also { it.sort() }
    println("window sort agrees with IntArray.sort: ${sorted.contentEquals(check)}")
    measure("sum, array") { sumArray(it) }
    measure("sum, lent reading") { sumReading(lend(it).reading()) }
}
