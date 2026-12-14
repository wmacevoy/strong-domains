/* What is claimed of Line, beside what is owed of it (gen/Line.owed): that a window lent to read
   is as it was, and that a refusal of an emplacer is final, are owed already. */
import small.*
import strong.Line

fun claimsOfLine() {
    /* Tickets added after the last, until the line holds `count` (at most MOST). */
    fun refill(line: Line, count: Int) {
        while (line.size < count) line.add(if (line.size == 0) 1 else line.at(line.size - 1) + 1)
    }

    claim("a ticket is added only after the last, while there is room; serve gives the first") {
        val line = Line()
        for (t in all<Int>()) for (u in all<Int>()) {
            val size = line.size
            val last = line.at(size - 1)
            val added = line.add(u)
            holds(added == (size < Line.MOST && (size == 0 || u > last)))
            holds(line.size == if (added) size + 1 else size)
            if (t < 0) {
                val before = line.size
                val first = line.at(0)
                holds(line.serve() == first && line.size == maxOf(0, before - 1))
            }
        }
    }
    claim("tickets added in order are served in that order") {
        for (n in all<Int>()) {
            val line = Line()
            val count = n.mod(Line.MOST + 2)
            for (i in 0 until count) line.add(i * 3)
            holds(line.size == minOf(count, Line.MOST))
            for (i in 0 until line.size) holds(line.serve() == i * 3)
            holds(line.size == 0)
        }
    }
    claim("addAll adds src[from, until) in turn until one is refused, and says how many") {
        val src = IntArray(512) { it * 2 + 1 }
        for (from in all<Int>()) for (span in all<Int>()) {
            val line = Line()
            refill(line, span.mod(Line.MOST + 1))
            val size = line.size
            val until = from + span.mod(40)
            val added = line.addAll(src, from, until)
            holds(added >= 0 && line.size == size + added)
            for (i in 0 until added) holds(line.at(size + i) == src[from + i])
        }
    }
    claim("serveInto writes the first n in order at dst[at, at + n), and nothing else of dst") {
        val dst = IntArray(80) { -it }
        val line = Line()
        for (at in all<Int>()) for (most in all<Int>()) {
            refill(line, (at xor most).mod(Line.MOST + 1))
            val size = line.size
            val expect = IntArray(size) { line.at(it) }
            val lent = dst.copyOf()
            val n = line.serveInto(dst, at, most)
            holds(n == if (at < 0 || most < 0 || most > dst.size - at) 0 else minOf(most, size))
            holds(line.size == size - n)
            for (i in dst.indices) holds(if (at >= 0 && i - at in 0 until n) dst[i] == expect[i - at] else dst[i] == lent[i])
            for (i in 0 until line.size) holds(line.at(i) == expect[n + i])
        }
    }
    claim("serveTo puts the first n in order, says n, and leaves the rest, the refused one first") {
        val line = Line()
        for (room in all<Int>()) for (most in all<Int>()) {
            refill(line, (room xor most).mod(Line.MOST + 1))
            val size = line.size
            val expect = IntArray(size) { line.at(it) }
            val out = Recorder(room)
            val n = line.serveTo(out, most)
            holds(n == out.taken.size)
            holds(n == maxOf(0, minOf(most, size, room)))
            for (i in 0 until n) holds(out.taken[i] == expect[i])
            holds(line.size == size - n)
            for (i in 0 until line.size) holds(line.at(i) == expect[n + i])
        }
    }
}
