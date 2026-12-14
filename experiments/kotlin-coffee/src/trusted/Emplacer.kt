/*
  The emplacer: what a domain is lent to give out values, as Strong::subarray is what it is lent to
  read and write in the C++. Trusted, not proved (as trusted/subarray.h is), and small.

  A domain lent one may only put, each value in turn: no index, so it cannot put out of place, and
  no read, so it cannot see what the caller's buffer held. A put the emplacer refuses is not taken,
  and is final: the domain puts nothing after it (a claim owed of every domain lent an emplacer).
*/
package trusted

interface IntEmplacer {
    /* The value taken (true), or refused (false): the emplacer is full. */
    fun put(v: Int): Boolean
}

/* The caller's side: an emplacer onto the caller's own array, made once and lent again at every
   call, so that a call allocates nothing. */
class ArrayEmplacer(private val a: IntArray) : IntEmplacer {
    private var start = 0
    private var at = 0
    private var end = 0

    /* Ready to take up to `room` values into a[from, from + room). */
    fun reset(from: Int, room: Int) {
        require(from >= 0 && room >= 0 && room <= a.size - from) { "outside the array" }
        start = from
        at = from
        end = from + room
    }

    /* How many were taken since the last reset; they are at a[from, from + taken). */
    val taken: Int get() = at - start

    override fun put(v: Int): Boolean {
        if (at >= end) return false
        a[at] = v
        at += 1
        return true
    }
}
