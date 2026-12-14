// refuse: M3 (a lent window captured by a lambda that outlives the call)
package red.captured

class Line {
    private var later: () -> Int = { 0 }
    fun addAll(src: IntArray, from: Int, until: Int): Int {
        later = { src[from] }
        return 0
    }
}
