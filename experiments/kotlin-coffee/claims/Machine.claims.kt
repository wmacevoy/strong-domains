/* What is claimed of Machine, beside what is owed of it (gen/Machine.owed): its invariant, that it
   owes at most 1000 cents at once, is owed of every call already. */
import small.*
import strong.Machine

fun claimsOfMachine() {
    claim("a drink is sold only on enough credit, and takes a pod, a cup and the credit; any other answer changes nothing") {
        val m = Machine()
        for (coin in all<Int>()) {
            m.takeChange()
            m.insert(coin)
            m.fill(coin)
            for (slot in all<Int>()) {
                m.restock(slot, 1)
                for (price in all<Int>()) {
                    val balance = m.balance
                    val level = m.level
                    val pods = m.podsIn(slot)
                    val answer = m.buy(slot, price)
                    if (answer == 0) {
                        holds(price in 0..balance)
                        holds(m.balance == 0 && m.level == level - Machine.CUP && m.podsIn(slot) == pods - 1)
                    } else {
                        holds(m.balance == balance && m.level == level && m.podsIn(slot) == pods)
                    }
                }
            }
        }
    }
}
