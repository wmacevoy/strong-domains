// refuse: M4 (a borrow held across a suspension point: others may run on what is lent)
package red.suspended

class Line {
    private var size = 0
    suspend fun addAll(src: IntArray, from: Int, until: Int): Int {
        kotlinx_yield()
        return src[from] + size
    }
    private suspend fun kotlinx_yield() {}
}
