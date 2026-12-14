/* What is claimed of PodRack, beside what is owed of it (gen/PodRack.owed). */
import small.*
import strong.PodRack

fun claimsOfPodRack() {
    claim("a pod is taken only from a slot 0 to 3 that has one") {
        val rack = PodRack()
        for (round in all<Int>()) for (slot in all<Int>()) {
            val before = rack.podsIn(slot)
            val taken = rack.take(slot)
            holds(taken == (slot in 0..3 && before > 0))
            holds(rack.podsIn(slot) == if (taken) before - 1 else before)
        }
    }
    claim("a restock fills a slot 0 to 3 up to 10, or is refused and changes nothing") {
        val rack = PodRack()
        for (slot in all<Int>()) for (pods in all<Int>()) {
            val before = rack.podsIn(slot)
            val stocked = rack.restock(slot, pods)
            holds(stocked == (slot in 0..3 && pods in 0..(10 - before)))
            holds(rack.podsIn(slot) == if (stocked) before + pods else before)
            rack.take(slot)
        }
    }
}
