// refuse: M3 (a lent emplacer kept: a later call would put into the caller's buffer after its loan)
package red.emplacer_kept

interface IntEmplacer { fun put(v: Int): Boolean }

class Line {
    private var out: IntEmplacer? = null
    fun serveTo(out: IntEmplacer, most: Int): Int {
        this.out = out
        return 0
    }
}
