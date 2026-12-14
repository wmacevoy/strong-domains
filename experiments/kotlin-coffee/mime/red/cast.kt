// refuse: M3 (a part lent to read, cast back to the class and written: Kotlin's const_cast)
package red.cast

interface CreditReading { val balance: Int }
class Credit : CreditReading {
    override var balance = 0
        private set
    fun pay(price: Int): Int { val c = balance - price; balance = 0; return c }
}
fun vend(credit: CreditReading, price: Int): Int {
    if (credit is Credit) credit.pay(price)
    return 0
}
