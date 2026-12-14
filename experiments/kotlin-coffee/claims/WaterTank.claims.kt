/* What is claimed of WaterTank, beside what is owed of it (gen/WaterTank.owed). */
import small.*
import strong.WaterTank

fun claimsOfWaterTank() {
    claim("water poured in runs over at 2000; none, or less, pours nothing") {
        val tank = WaterTank()
        for (drawn in all<Int>()) for (ml in all<Int>()) {
            tank.draw(drawn)
            val before = tank.level
            tank.fill(ml)
            holds(tank.level == if (ml <= 0) before else minOf(2000L, before.toLong() + ml).toInt())
        }
    }
    claim("water is drawn only when there is that much") {
        val tank = WaterTank()
        for (poured in all<Int>()) for (ml in all<Int>()) {
            tank.fill(poured)
            val before = tank.level
            val drawn = tank.draw(ml)
            holds(drawn == (ml in 0..before))
            holds(tank.level == if (drawn) before - ml else before)
        }
    }
}
