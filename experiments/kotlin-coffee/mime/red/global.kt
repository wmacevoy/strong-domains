// refuse: M5 (a global: state every caller shares)
package red.global

class Counter {
    companion object {
        var served = 0
    }
    fun serve(): Int { served += 1; return served }
}
