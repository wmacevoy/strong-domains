// refuse: M2 (a reference into the domain's state given out)
package red.returned

class PodRack {
    private val count = IntArray(4) { 10 }
    fun counts(): IntArray = count
}
