/* What is claimed of Credit, beside what is owed of it with nobody writing it (gen/Credit.owed).
   A test that is not run as written: all<Int>() says every Int; run small, it is a sample. */
import small.*
import strong.Credit

fun claimsOfCredit() {
    claim("a coin is taken only when it is 5, 10, 25 or 100 and the balance stays at most 1000") {
        val credit = Credit()
        for (cents in all<Int>()) {
            val before = credit.balance
            val taken = credit.insert(cents)
            holds(taken == ((cents == 5 || cents == 10 || cents == 25 || cents == 100) && cents <= 1000 - before))
            holds(credit.balance == if (taken) before + cents else before)
        }
    }
    claim("a price paid gives back the change and leaves nothing; a price it cannot pay changes nothing") {
        for (a in all<Int>()) for (b in all<Int>()) for (price in all<Int>()) {
            val credit = Credit()
            credit.insert(a)
            credit.insert(b)
            val before = credit.balance
            val change = credit.pay(price)
            val paid = price in 0..before
            holds(change == if (paid) before - price else 0)
            holds(credit.balance == if (paid) 0 else before)
        }
    }
    claim("a refund gives back the whole balance and leaves nothing") {
        for (a in all<Int>()) for (b in all<Int>()) {
            val credit = Credit()
            credit.insert(a)
            credit.insert(b)
            val before = credit.balance
            holds(credit.refund() == before)
            holds(credit.balance == 0)
        }
    }
}
