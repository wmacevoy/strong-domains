// refuse: M3 (a lent window kept in a field: the C++ "a reference kept")
package red.kept

class Line {
    private var last = IntArray(0)
    fun addAll(src: IntArray, from: Int, until: Int): Int {
        last = src
        return until - from
    }
}
