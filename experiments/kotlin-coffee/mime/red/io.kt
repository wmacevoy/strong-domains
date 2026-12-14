// refuse: M5 (the logic touches the world)
package red.io

class WaterTank {
    var level = 2000
        private set
    fun draw(ml: Int): Boolean {
        println("drawing $ml")
        level -= ml
        return true
    }
}
