// refuse: M6 (a domain lent to write: as the C++ T& of a proved class, not yet)
package red.lent_to_write

class Credit {
    var balance = 0
        private set
    fun refund(): Int { val b = balance; balance = 0; return b }
}
fun drain(credit: Credit): Int = credit.refund()
