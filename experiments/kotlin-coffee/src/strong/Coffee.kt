/*
  The pod coffee machine's domains, as strong-coffee has them in src/strong/, its headers (7-claims), in Kotlin.
  Each keeps its state private; values cross its ABI, or a borrow: lent for one call, kept by no one.

  Kotlin has no unsigned primitive in common use, so where the C++ takes a uint32_t, each entry here
  takes an Int and refuses one below zero: the type says less, so a branch says it instead.
*/
package strong

/* What a domain lends to be read: only vals, so it is `const T&` as far as the type can say. A
   cast of it back to the class (`as Credit`) would undo that; the mime refuses one (rule M3). */
interface CreditReading { val balance: Int }
interface PodsReading { fun podsIn(slot: Int): Int }
interface WaterReading { val level: Int }

/* Credit: the money put in and not yet spent; never more than 1000 cents. */
class Credit : CreditReading {
    override var balance = 0
        private set

    /* A coin: 5, 10, 25 or 100 cents, while the balance stays at most 1000; any other is refused. */
    fun insert(cents: Int): Boolean {
        if (cents != 5 && cents != 10 && cents != 25 && cents != 100) return false
        if (cents > 1000 - balance) return false
        balance += cents
        return true
    }

    /* A price paid: the change comes back and nothing is left; a price more than the balance, or
       below zero, is not paid and nothing changes. */
    fun pay(price: Int): Int {
        if (price < 0 || price > balance) return 0
        val change = balance - price
        balance = 0
        return change
    }

    fun refund(): Int {
        val all = balance
        balance = 0
        return all
    }

    fun invariant(): Boolean = balance in 0..1000
}

/* PodRack: four slots, each at most 10 pods. */
class PodRack : PodsReading {
    private val count = IntArray(4) { 10 }

    override fun podsIn(slot: Int): Int = if (slot in 0..3) count[slot] else 0

    fun take(slot: Int): Boolean {
        if (slot !in 0..3 || count[slot] == 0) return false
        count[slot] -= 1
        return true
    }

    fun restock(slot: Int, pods: Int): Boolean {
        if (slot !in 0..3 || pods < 0 || pods > 10 - count[slot]) return false
        count[slot] += pods
        return true
    }

    fun invariant(): Boolean = count.all { it in 0..10 }
}

/* WaterTank: at most 2000 ml. */
class WaterTank : WaterReading {
    override var level = 2000
        private set

    /* Water poured in; what does not fit runs over; less than none pours nothing. */
    fun fill(ml: Int) {
        if (ml <= 0) return
        level = if (ml > 2000 - level) 2000 else level + ml
    }

    fun draw(ml: Int): Boolean {
        if (ml < 0 || level < ml) return false
        level -= ml
        return true
    }

    fun invariant(): Boolean = level in 0..2000
}

/* vend: may a drink be sold? A domain of one function (strong-coffee 3-domains to 5-strong), lent
   the three parts to read, for this call. Answers 0 sold, 1 not enough credit, 2 sold out (or no
   such slot), 3 out of water. */
fun vend(credit: CreditReading, price: Int, rack: PodsReading, slot: Int, tank: WaterReading): Int {
    if (price < 0 || credit.balance < price) return 1
    if (rack.podsIn(slot) == 0) return 2
    if (tank.level < Machine.CUP) return 3
    return 0
}

/* Machine: the parts, and the one home of the rules that span them: a drink is sold only when vend
   says so; the machine owes at most 1000 cents at once (credit not spent, change not given back). */
class Machine {
    companion object {
        const val CUP = 250
        const val OWED = 1000
    }

    private val credit = Credit()
    private val rack = PodRack()
    private val tank = WaterTank()
    private var change = 0

    fun insert(cents: Int): Boolean {
        if (cents < 0 || cents > OWED - credit.balance - change) return false
        return credit.insert(cents)
    }

    /* 0 sold, 1 not enough credit, 2 sold out, 3 out of water; nothing changes unless sold. */
    fun buy(slot: Int, price: Int): Int {
        val answer = vend(credit, price, rack, slot, tank)   // the parts lent to read, kept by no one
        if (answer != 0) return answer
        val paid = credit.balance
        rack.take(slot)
        tank.draw(CUP)
        credit.pay(price)
        change += paid - price
        return 0
    }

    fun takeChange(): Int {
        val c = change
        change = 0
        return c
    }

    fun refund(): Int {
        val all = credit.balance + change
        credit.refund()
        change = 0
        return all
    }

    fun restock(slot: Int, pods: Int): Boolean = rack.restock(slot, pods)
    fun fill(ml: Int) { tank.fill(ml) }

    val balance: Int get() = credit.balance
    fun podsIn(slot: Int): Int = rack.podsIn(slot)
    val level: Int get() = tank.level

    fun invariant(): Boolean =
        credit.invariant() && rack.invariant() && tank.invariant() && change in 0..(OWED - credit.balance)
}

/* Line: tickets served in order, room for 64; the tickets held are increasing. */
class Line {
    companion object { const val MOST = 64 }

    private val ticket = IntArray(MOST)
    var size = 0
        private set

    fun at(place: Int): Int = if (place in 0 until size) ticket[place] else 0

    fun add(t: Int): Boolean {
        if (size >= MOST) return false
        if (size > 0 && t <= ticket[size - 1]) return false
        ticket[size] = t
        size += 1
        return true
    }

    fun serve(): Int {
        if (size == 0) return 0
        val first = ticket[0]
        ticket.copyInto(ticket, 0, 1, size)
        size -= 1
        return first
    }

    /* A borrow to read: the caller's tickets src[from, until), added in turn until one is refused.
       Answers how many were added. A window outside src adds none (no prover here to make it a pre). */
    fun addAll(src: IntArray, from: Int, until: Int): Int {
        if (from < 0 || until > src.size || from > until) return 0
        var added = 0
        for (i in from until until) {
            if (!add(src[i])) break
            added += 1
        }
        return added
    }

    /* A borrow to write: up to `most` tickets served into dst[at, at + most), in order; nothing else
       of dst is touched. Answers how many were served. */
    fun serveInto(dst: IntArray, at: Int, most: Int): Int {
        if (at < 0 || most < 0 || most > dst.size - at) return 0
        val n = if (most < size) most else size
        ticket.copyInto(dst, at, 0, n)
        ticket.copyInto(ticket, 0, n, size)
        size -= n
        return n
    }

    /* Lent an emplacer: up to `most` tickets served, each put to `out` in order. A ticket `out`
       refuses stays first in line, and nothing more is put. Answers how many were served. No
       window, so no bounds to check and no frame to claim: the emplacer has no index. */
    fun serveTo(out: trusted.IntEmplacer, most: Int): Int {
        var n = 0
        while (n < most && n < size && out.put(ticket[n])) n += 1
        ticket.copyInto(ticket, 0, n, size)
        size -= n
        return n
    }

    fun invariant(): Boolean {
        if (size !in 0..MOST) return false
        for (i in 1 until size) if (ticket[i - 1] >= ticket[i]) return false
        return true
    }
}
