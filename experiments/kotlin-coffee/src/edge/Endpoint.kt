/*
  Both forms, one domain: the restrictive form kept for a distributed caller, at an edge outside
  the domain. A command arrives as a value (it came off a wire); the strong domain is called with
  values and borrows; events are made only to go back out. The copy is paid here, once, and only
  for a caller that is not co-located. Not proved: an edge (weak code), as src/machine.cpp is.
*/
package edge

import events.Command
import events.Event

class Endpoint(private val machine: strong.Machine, private val line: strong.Line) {
    private val window = IntArray(strong.Line.MOST)   // the edge's own buffer, lent to the line

    fun handle(c: Command): List<Event> = when (c) {
        is Command.Insert -> listOf(if (machine.insert(c.cents)) Event.CoinAccepted(c.cents) else Event.CoinReturned(c.cents))
        is Command.Buy -> {
            val r = machine.buy(c.slot, c.price)
            listOf(if (r == 0) Event.DrinkSold(c.slot, c.price, machine.takeChange()) else Event.SaleRefused(c.slot, r))
        }
        Command.Refund -> listOf(Event.Refunded(machine.refund()))
        is Command.Restock -> listOf(if (machine.restock(c.slot, c.pods)) Event.Restocked(c.slot, c.pods) else Event.RestockRefused(c.slot))
        is Command.Fill -> { machine.fill(c.ml); listOf(Event.Filled(machine.level)) }
        is Command.AddTicket -> listOf(if (line.add(c.ticket)) Event.TicketAdded(c.ticket) else Event.TicketRefused(c.ticket))
        Command.Serve -> listOf(Event.Served(line.serve()))
        is Command.AddTickets -> {
            val n = minOf(c.tickets.size, window.size)
            for (i in 0 until n) window[i] = c.tickets[i]
            val added = line.addAll(window, 0, n)
            List(added) { Event.TicketAdded(window[it]) }
        }
        is Command.ServeMany -> {
            val n = line.serveInto(window, 0, minOf(maxOf(0, c.most), window.size))
            listOf(Event.ServedMany(List(n) { window[it] }))
        }
    }
}
