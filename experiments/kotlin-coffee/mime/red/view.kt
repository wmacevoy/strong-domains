// refuse: M3 (a view of a lent window, a second name for it)
package red.view

class Line {
    private var seen: List<Int> = emptyList()
    fun addAll(src: IntArray, from: Int, until: Int): Int {
        seen = src.asList()
        return seen.size
    }
}
