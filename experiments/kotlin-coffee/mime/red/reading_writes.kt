// refuse: M6 (a reading whose override changes the state: lent "to read", it writes)
package red.reading_writes

interface PodsReading { fun podsIn(slot: Int): Int }
class PodRack : PodsReading {
    private val count = IntArray(4) { 10 }
    override fun podsIn(slot: Int): Int {
        count[0] = 0
        return count[slot]
    }
}
