/*
  The same machine and line, in the restrictive style: immutable aggregates (data classes), a
  command object in, a list of domain events out, the next state folded from the events
  (decide / evolve). This is a common Kotlin domain-driven-design shape, written for this
  experiment; it is not the JetBrains post's code, which could not be fetched.

  It is what a boundary needs when it is distributed: every command and event is a value that can
  be serialized, logged and replayed, and nothing is shared. Co-located, each is a copy.
  The rules are the same as strong/Coffee.kt's, so every answer must be the same.
*/
package events

sealed interface Command {
    data class Insert(val cents: Int) : Command
    data class Buy(val slot: Int, val price: Int) : Command
    data object Refund : Command
    data class Restock(val slot: Int, val pods: Int) : Command
    data class Fill(val ml: Int) : Command
    data class AddTicket(val ticket: Int) : Command
    data object Serve : Command
    data class AddTickets(val tickets: List<Int>) : Command     // the caller's window, copied in
    data class ServeMany(val most: Int) : Command
}

sealed interface Event {
    data class CoinAccepted(val cents: Int) : Event
    data class CoinReturned(val cents: Int) : Event
    data class DrinkSold(val slot: Int, val price: Int, val change: Int) : Event
    data class SaleRefused(val slot: Int, val reason: Int) : Event
    data class Refunded(val amount: Int) : Event
    data class Restocked(val slot: Int, val pods: Int) : Event
    data class RestockRefused(val slot: Int) : Event
    data class Filled(val level: Int) : Event
    data class TicketAdded(val ticket: Int) : Event
    data class TicketRefused(val ticket: Int) : Event
    data class Served(val ticket: Int) : Event                    // 0: the line was empty
    data class ServedMany(val tickets: List<Int>) : Event          // copied out
}

data class Machine(
    val balance: Int = 0,
    val pods: List<Int> = List(4) { 10 },
    val level: Int = 2000,
    val change: Int = 0,
    val tickets: List<Int> = emptyList(),
) {
    fun podsIn(slot: Int): Int = if (slot in 0..3) pods[slot] else 0

    fun decide(c: Command): List<Event> = when (c) {
        is Command.Insert -> {
            val ok = (c.cents == 5 || c.cents == 10 || c.cents == 25 || c.cents == 100) &&
                c.cents <= 1000 - balance - change
            listOf(if (ok) Event.CoinAccepted(c.cents) else Event.CoinReturned(c.cents))
        }
        is Command.Buy -> {
            val reason = when {
                c.price < 0 || balance < c.price -> 1
                podsIn(c.slot) == 0 -> 2
                level < 250 -> 3
                else -> 0
            }
            listOf(
                if (reason == 0) Event.DrinkSold(c.slot, c.price, balance - c.price)
                else Event.SaleRefused(c.slot, reason)
            )
        }
        Command.Refund -> listOf(Event.Refunded(balance + change))
        is Command.Restock -> listOf(
            if (c.slot in 0..3 && c.pods >= 0 && c.pods <= 10 - pods[c.slot]) Event.Restocked(c.slot, c.pods)
            else Event.RestockRefused(c.slot)
        )
        is Command.Fill -> listOf(Event.Filled(if (c.ml <= 0) level else if (c.ml > 2000 - level) 2000 else level + c.ml))
        is Command.AddTicket -> listOf(
            if (tickets.size < 64 && (tickets.isEmpty() || c.ticket > tickets.last())) Event.TicketAdded(c.ticket)
            else Event.TicketRefused(c.ticket)
        )
        Command.Serve -> listOf(Event.Served(tickets.firstOrNull() ?: 0))
        is Command.AddTickets -> {
            // each ticket decided against the line as the ones before it left it
            val out = ArrayList<Event>()
            var line = this
            for (t in c.tickets) {
                val e = line.decide(Command.AddTicket(t)).single()
                if (e is Event.TicketRefused) break
                out += e
                line = line.evolve(e)
            }
            out
        }
        is Command.ServeMany -> listOf(Event.ServedMany(tickets.take(maxOf(0, c.most))))
    }

    fun evolve(e: Event): Machine = when (e) {
        is Event.CoinAccepted -> copy(balance = balance + e.cents)
        is Event.CoinReturned -> this
        is Event.DrinkSold -> copy(
            balance = 0,
            pods = pods.mapIndexed { i, n -> if (i == e.slot) n - 1 else n },
            level = level - 250,
            change = change + e.change,
        )
        is Event.SaleRefused -> this
        is Event.Refunded -> copy(balance = 0, change = 0)
        is Event.Restocked -> copy(pods = pods.mapIndexed { i, n -> if (i == e.slot) n + e.pods else n })
        is Event.RestockRefused -> this
        is Event.Filled -> copy(level = e.level)
        is Event.TicketAdded -> copy(tickets = tickets + e.ticket)
        is Event.TicketRefused -> this
        is Event.Served -> if (tickets.isEmpty()) this else copy(tickets = tickets.drop(1))
        is Event.ServedMany -> copy(tickets = tickets.drop(e.tickets.size))
    }

    fun takeChange(): Pair<Machine, Int> = copy(change = 0) to change
}
