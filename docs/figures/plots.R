# All data plots: Rscript figures/plots.R [NAME...]. Each reads data/NAME.csv, which plots.py and
# ../data/generate.mjs write.

source(file.path(dirname(sub("^--file=", "", grep("^--file=", commandArgs(FALSE), value = TRUE))), "theme.R"))
FIGURES <- list()

# ---- Runs that a page describes ----

part <- function(d, name) { p <- d[d$series == name, ]; names(p) <- c("series", "x", "y"); p }
curve <- function(p, colour, line = "solid") geom_line(data = p, aes(x, y), colour = C[[colour]], linewidth = LINE, linetype = line)
stairs <- function(p, colour) geom_step(data = p, aes(x, y), colour = C[[colour]], linewidth = LINE)
across <- function(name, to, by, from = 0, last = TRUE, labels = plain, high = to)
  scale_x_continuous(if (last) name, limits = c(from, high), breaks = seq(from, to, by), labels = labels, expand = expansion(0))
up <- function(name, to, by, labels = plain) scale_y_continuous(name, limits = c(0, to), breaks = seq(0, to, by), labels = labels, expand = expansion(0))
bare <- theme(axis.text.x = element_blank(), axis.title.x = element_blank())
ends <- theme(plot.margin = margin(8, 22, 6, 2))  # room for the last number of an axis
peak <- function(p) p[which.max(p$y), ]
last_of <- function(p) p[nrow(p), ]
KB <- "Queue (kB)"

FIGURES$dcqcn <- list(height = 800, plot = function(d) {
  part <- function(name) d[d$series == name, ]
  rate <- part("rate")
  end <- max(rate$ms)
  time <- function(last = FALSE)
    scale_x_continuous(name = if (last) "Time (ms)", breaks = seq(0, 0.8, 0.2), limits = c(0, 0.84), expand = expansion(c(0, 0.01)))

  # The first cut after an increase, and alpha at that time
  up <- c(TRUE, diff(rate$value) >= 0)
  first <- which(up & c(diff(rate$value) < 0, FALSE))
  top <- data.frame(ms = rate$ms[first + 1], value = rate$value[first])
  alpha <- part("alpha")
  top$alpha <- sapply(top$ms, function(t) tail(alpha$value[alpha$ms <= t], 1))

  both <- rbind(part("target"), rate)
  both$series <- factor(both$series, levels = c("rate", "target"))
  a <- ggplot(both, aes(ms, value, colour = series, linetype = series)) +
    geom_step(linewidth = LINE) +
    boxes(top, aes(ms, value, label = sprintf("%.0f", value)), vjust = 0.5, hjust = -0.25) +
    scale_colour_manual(values = c(rate = C$flow1, target = C$quiet), labels = c("Current rate", "Target rate")) +
    scale_linetype_manual(values = c(rate = "solid", target = "22"), labels = c("Current rate", "Target rate")) +
    scale_y_continuous("Rate (Gbit/s)", limits = c(0, 110), breaks = seq(0, 100, 25)) + time() + look() + bare
  b <- ggplot(alpha, aes(ms, value)) +
    geom_step(linewidth = LINE, colour = C$marked) +
    boxes(top, aes(ms, alpha, label = sprintf("%.2f", alpha), vjust = ifelse(alpha < 0.2, -0.5, 1.5)), hjust = 0.25) +
    scale_y_continuous("alpha", limits = c(0, 1.05), breaks = c(0, 0.5, 1)) + time() + look() + bare

  q <- part("queue")
  # A peak is the highest value between two times at which the port is almost empty.
  full <- q[q$value > 30, ]
  group <- cumsum(c(TRUE, diff(full$ms) > 0.05))
  peaks <- do.call(rbind, lapply(split(full, group), function(g) g[which.max(g$value), ]))
  c <- ggplot() + area(q$ms, q$value, "queue") +
    geom_hline(yintercept = 30, colour = C$marked, linetype = "22", linewidth = LINE * 0.7) +
    words(0.415, 42, "marks begin", "marked") +
    boxes(peaks, aes(ms, value, label = round(value), hjust = ifelse(ms < 0.05, 0.2, 0.5))) +
    scale_y_continuous("Queue (kB)", limits = c(0, 145), breaks = seq(0, 120, 40), expand = expansion(c(0, 0))) +
    time(TRUE) + look()
  stack(a, b, c, heights = c(1.15, 0.75, 1.05))
})

FIGURES$plb <- list(height = 400, plot = function(d) {
  without <- part(d, "without"); with <- part(d, "with")
  ggplot() + moment(0.52, "marked") + curve(without, "quiet") + curve(with, "flow1") +
    heads(0.5, 93, "moves to a free path", "marked", hjust = 1) + heads(0.66, 75, "with PLB", "flow1", hjust = 1) +
    heads(0.97, 10, "without PLB, it stays", "quiet", hjust = 1) +
    across("Time (ms)", 1.2, 0.2, high = 1.25) + up("Rate (Gbit/s)", 100, 25) + look()
})

FIGURES$`ecn-queue` <- list(height = 400, plot = function(d) {
  reno <- part(d, "reno"); dctcp <- part(d, "dctcp")
  ggplot() + area(dctcp$x, dctcp$y, "queue") + level(30, "marked") + stairs(reno, "quiet") +
    boxes(peak(reno), aes(x, y, label = round(y))) + boxes(peak(dctcp), aes(x, y, label = round(y)), vjust = -0.5) +
    heads(0.2, 77, "Reno, without marks", "quiet") + heads(0.52, 38, "marks begin", "marked") +
    words(0.34, 9, "DCTCP, with marks", "ink", hjust = 0.5) +
    across("Time (ms)", 0.7, 0.1) + up(KB, 110, 25) + look() + ends
})

FIGURES$`ecn-probability` <- list(height = 370, plot = function(d) {
  low <- part(d, "low"); high <- part(d, "high"); example <- part(d, "example")
  jump <- last_of(low)
  ggplot() + annotate("segment", x = jump$x, xend = jump$x, y = jump$y, yend = 1, colour = C$marked, linetype = "22", linewidth = LINE * 0.7) +
    curve(low, "marked") + curve(high, "marked") +
    geom_point(data = example, aes(x, y), colour = C$marked, size = POINT) +
    boxes(rbind(example, jump), aes(x, y, label = y), hjust = 0.5, vjust = -0.5) +
    heads(5, 0.12, "never", "quiet") + heads(60, 0.88, "always", "quiet") +
    across("Waiting, with the new packet (kB)", 70, 10) + up("Probability of a mark", 1.1, 0.25) + look() + ends
})

FIGURES$`trimming-run` <- list(height = 400, plot = function(d) {
  a <- part(d, "without"); b <- part(d, "trimming")
  done <- rbind(last_of(a), last_of(b))
  ggplot() + stairs(a, "quiet") + stairs(b, "flow1") +
    boxes(done, aes(x, y, label = sprintf("%.0f \u00b5s", x))) +
    heads(37, 52, "without trimming:\na timeout of 50 \u00b5s", "quiet") + heads(20, 90, "with trimming", "flow1", hjust = 0) +
    across("Time (\u00b5s)", 70, 10) + up("Packets arrived", 118, 25) + look() + ends
})

FIGURES$pfc <- list(height = 400, plot = function(d) {
  q <- part(d, "queue"); halt <- part(d, "paused")
  low <- q[q$x > halt$x[1] & q$x < halt$x[2], ]; low <- low[which.min(low$y), ]
  ggplot() + span(halt$x, halt$y, "paused") + level(40, "marked") + level(30) + stairs(q, "queue") +
    boxes(peak(q[q$x < 12, ]), aes(x, y, label = round(y))) + boxes(low, aes(x, y, label = round(y)), vjust = 1.35) +
    words(mean(c(halt$x[1], halt$y[1])), 8, "host\npaused", "paused", hjust = 0.5) +
    heads(0.3, 44, "xoff: pause", "marked", hjust = 0) + heads(0.3, 34, "xon: go on", "quiet", hjust = 0) +
    across("Time (\u00b5s)", 20, 5) + up(KB, 56, 10) + look() + ends
})

FIGURES$wan <- list(height = 400, plot = function(d) {
  p <- part(d, "arrived")
  ggplot() + stairs(p, "flow1") + boxes(last_of(p), aes(x, y, label = sprintf("%.0f ms", x)), vjust = -0.4, hjust = 0.7) +
    annotate("segment", x = 360, xend = 386.6, y = 450, yend = 450, colour = C$marked, linewidth = LINE) +
    heads(373, 340, "one round trip,\n26.6 ms", "marked") +
    across("Time (ms)", 500, 100, high = 520) + up("Arrived (kB)", 1150, 250) + look()
})

FIGURES$senders <- list(height = 720, plot = function(d) {
  names <- c("DCQCN", "HPCC", "Swift", "NSCC")
  one <- function(name) {
    q <- part(d, name); done <- part(d, paste(name, "done")); last <- name == "NSCC"
    top <- peak(q)
    p <- ggplot() + area(q$x, q$y, "queue") + geom_vline(xintercept = done$x, colour = C$flow1, linewidth = LINE) +
      boxes(top, aes(x, y, label = round(y)), hjust = if (top$x < 0.06) -0.35 else 0.5, vjust = if (top$y > 100) 0.6 else -0.3) +
      boxes(data.frame(x = done$x, y = 112), aes(x, y, label = sprintf("done: %.2f ms", x)), hjust = 1.06, vjust = 0.5) +
      heads(0.3, 112, name) +
      across("Time (ms)", 0.8, 0.2, last = last, high = 0.9) + up(KB, 140, 50) + look()
    if (last) p else p + bare
  }
  do.call(stack, c(lapply(names, one), titles = "collect"))
})

FIGURES$`tcp-window` <- list(height = 680, plot = function(d) {
  parts <- grep("^window", unique(d$series), value = TRUE)
  repair <- part(d, "repair"); q <- part(d, "queue"); lost <- part(d, "lost")
  tops <- do.call(rbind, lapply(parts[1:3], function(n) peak(part(d, n))))
  starts <- do.call(rbind, lapply(parts[-1], function(n) part(d, n)[1, ]))
  a <- ggplot() + span(repair$x, repair$y, "quiet") + lapply(parts, function(n) curve(part(d, n), "flow1")) +
    boxes(tops, aes(x, y, label = round(y))) + boxes(starts, aes(x, y, label = round(y)), vjust = 1.4) +
    heads(0.08, 74, "repairs", "quiet", hjust = 0) + across("", 0.6, 0.1, last = FALSE, high = 0.68) +
    up("Window (kB)", 84, 20) + look() + bare
  b <- ggplot() + area(q$x, q$y, "queue") + crosses(lost$x, 44) + heads(0.05, 46, "packets lost", "dropped", hjust = 0) +
    across("Time (ms)", 0.6, 0.1, high = 0.68) + up(KB, 52, 10) + look()
  stack(a, b)
})

FIGURES$`tcp-growth` <- list(height = 440, plot = function(d) {
  colours <- c(Reno = "flow1", CUBIC = "flow2", DCTCP = "flow4")
  names(d) <- c("series", "x", "y")
  d$who <- factor(sub(" .*", "", d$series), levels = names(colours))
  ggplot(d, aes(x, y, group = series, colour = who)) + geom_line(linewidth = LINE) +
    scale_colour_manual(values = setNames(unlist(C[colours]), names(colours)), labels = c("Reno", "CUBIC", "DCTCP, with marks")) +
    across("Time (ms)", 0.6, 0.1, high = 0.68) + up("Window (kB)", 80, 20) + look()
})

FIGURES$bbr <- list(height = 680, plot = function(d) {
  r <- part(d, "rate"); q <- part(d, "queue"); q$y <- q$y / 1000
  a <- ggplot() + span(0.16, 0.185, "quiet") + curve(r, "flow1") +
    boxes(peak(r), aes(x, y, label = sprintf("%.1f", y)), hjust = 0.5) +
    words(0.01, 2.75, "Startup") + words(0.172, 2.3, "Drain", hjust = 0.5) + words(0.2, 2.75, "ProbeBW") +
    heads(0.8, 1.6, "tries for more", "flow1", hjust = 1) +
    across("", 0.8, 0.2, last = FALSE, high = 0.9) + up("Rate (Gbit/s)", 3, 1) + look() + bare
  late <- q[q$x > 0.5, ]
  b <- ggplot() + area(q$x, q$y, "queue") + boxes(rbind(peak(q), peak(late)), aes(x, y, label = sprintf("%.1f", y)), hjust = 0.5) +
    across("Time (s)", 0.8, 0.2, high = 0.9) + up("Queue (MB)", 1.65, 0.5) + look()
  stack(a, b)
})

FIGURES$hpcc <- list(height = 640, plot = function(d) {
  r <- part(d, "rate"); q <- part(d, "queue")
  a <- ggplot() + level(50) + curve(r, "flow1") + boxes(rbind(r[which.min(r$y), ], last_of(r)), aes(x, y, label = round(y)), vjust = 1.4, hjust = c(0.5, 1.1)) +
    heads(5.5, 92, "first window", "flow1", hjust = 0) + heads(59, 60, "the slow link", "quiet", hjust = 1) +
    across("", 60, 10, last = FALSE) + up("Rate (Gbit/s)", 112, 25) + look() + bare + ends
  b <- ggplot() + area(q$x, q$y, "queue") + boxes(peak(q), aes(x, y, label = round(y))) +
    across("Time (\u00b5s)", 60, 10) + up(KB, 28, 10) + look() + ends
  stack(a, b)
})

FIGURES$swift <- list(height = 640, plot = function(d) {
  t <- part(d, "delay"); q <- part(d, "queue")
  a <- ggplot() + level(6, "marked") + level(3.34) + curve(t, "flow1") +
    heads(4, 6.8, "target", "marked", hjust = 0) + heads(296, 2.5, "without a queue", "quiet", hjust = 1) +
    across("", 300, 50, last = FALSE) + up("Packet and ACK (\u00b5s)", 8, 2) + look() + bare + ends
  b <- ggplot() + area(q$x, q$y, "queue") + boxes(peak(q), aes(x, y, label = round(y))) +
    across("Time (\u00b5s)", 300, 50) + up(KB, 25, 10) + look() + ends
  stack(a, b)
})

FIGURES$nscc <- list(height = 400, plot = function(d) {
  a <- part(d, "without"); b <- part(d, "marks")
  low <- b[b$x > 30, ]; low <- low[which.min(low$y), ]
  ggplot() + area(b$x, b$y, "queue") + stairs(a, "quiet") +
    boxes(peak(a), aes(x, y, label = round(y)), vjust = -0.3) + boxes(rbind(low, peak(b[b$x > 145, ])), aes(x, y, label = round(y)), vjust = c(1.5, -0.5), hjust = c(0.3, 1.1)) +
    heads(80, 46, "without marks", "quiet") + words(80, 5, "with marks", hjust = 0.5) +
    across("Time (\u00b5s)", 150, 25) + up(KB, 52, 10) + look() + ends
})

FIGURES$falcon <- list(height = 600, plot = function(d) {
  one <- function(name, title, last) {
    q <- part(d, name); lost <- part(d, paste(name, "lost"))
    p <- ggplot() + geom_ribbon(data = steps(q$x, q$y), aes(x, ymin = 0, ymax = y), fill = C$queue_fill) + stairs(q, "queue") + level(20, "dropped") +
      (if (nrow(lost)) list(crosses(lost$x, 22.5), words(119, 23, "packets lost", "dropped"))) +
      (if (!last) words(80.6, 23, "full", "dropped")) +
      across("Time (\u00b5s)", 150, 10, from = 80, last = last) + up(KB, 26, 10) + labs(title = title) + look() + ends
    if (last) p else p + bare
  }
  stack(one("sixteen", "An ACK for 16 packets", FALSE), one("each", "An ACK for each packet", TRUE), titles = "collect")
})

FIGURES$`spraying-order` <- list(height = 420, plot = function(d) {
  d$path <- sub("path", "flow", d$series)
  d <- d[order(d$us), ]
  late <- which(d$packet < cummax(d$packet))
  d$late <- seq_len(nrow(d)) %in% late
  five <- d[d$late, ][2, ]
  ggplot(d, aes(us, packet, fill = path, colour = path)) + geom_point(shape = 21, size = POINT + 0.6, stroke = 1) +
    scale_fill_manual(values = setNames(unlist(C[paste0("flow", 1:4, "_fill")]), paste0("flow", 1:4))) +
    scale_colour_manual(values = setNames(unlist(C[paste0("flow", 1:4)]), paste0("flow", 1:4))) +
    heads(five$us + 0.12, five$packet - 1.5, sprintf("packet %d arrives after packet %d", five$packet, five$packet + 1), hjust = 0) +
    scale_x_continuous("Arrival at host 4 (\u00b5s)", limits = c(3.3, 6.4), breaks = seq(3.5, 6, 0.5), labels = function(v) sprintf("%.1f", v), expand = expansion(0)) +
    scale_y_continuous("Number of the packet", limits = c(-1.5, 33), breaks = seq(0, 30, 10), expand = expansion(0)) +
    look() + theme(legend.position = "none")
})

FIGURES$`two-flows` <- list(height = 440, plot = function(d) {
  both <- list(list(part(d, "flow0"), "flow1"), list(part(d, "flow1"), "flow2"))
  panel <- function(from, to, x, y_name) {
    cut <- function(p) {
      before <- p[p$x < from, ]
      p <- p[p$x >= from & p$x <= to, ]
      rbind(data.frame(series = "", x = from, y = if (nrow(before)) last_of(before)$y else 0), p, data.frame(series = "", x = to, y = if (nrow(p)) last_of(p)$y else last_of(before)$y))
    }
    ggplot() + lapply(both, function(b) stairs(cut(b[[1]]), b[[2]])) + x + up(y_name, 230, 50) + look()
  }
  s <- 1e6
  ends_at <- last_of(both[[2]][[1]]); first_end <- last_of(both[[1]][[1]])
  a <- panel(0, 250, scale_x_continuous("Time (\u00b5s)", breaks = c(0, 100, 200), expand = expansion(0)), "Arrived (kB)") +
    boxes(first_end, aes(x, y, label = sprintf("%.0f \u00b5s", x)), hjust = 0.8)
  b <- panel(s, s + 470, scale_x_continuous("Time", breaks = s + c(0, 200, 400), labels = c("1 s", "+ 200 \u00b5s", "+ 400 \u00b5s"), expand = expansion(0)), NULL) +
    boxes(ends_at, aes(x, y, label = sprintf("1 s + %.0f \u00b5s", x - s)), hjust = 0.85) +
    heads(s + 15, 183, "flow 0 is complete", "flow1", hjust = 0) + heads(s + 15, 105, "flow 1 begins again\nafter its timeout", "flow2", hjust = 0) +
    theme(axis.text.y = element_blank(), axis.title.y = element_blank())
  wrap_plots(a, b, nrow = 1, widths = c(0.55, 1)) + plot_annotation(theme = theme(plot.background = element_blank(), plot.margin = margin(0, 0, 0, 0)))
})

# ---- Time lines: a row for each host or GPU ----

# `kinds` gives each word of the table its colour and, if it has one, its name in the legend.
lanes <- function(d, kinds, who, x, upper = NULL, names = NULL) {
  n <- max(d$row) + 1
  y <- n - d$row
  half <- if (is.null(upper)) rep(0.39, nrow(d)) else 0.2
  mid <- if (is.null(upper)) y else y + ifelse(d$what == upper, 0.2, -0.2)
  d$low <- mid - half; d$high <- mid + half; d$mid <- mid
  d$what <- factor(d$what, levels = names(kinds))
  fill <- unlist(C[paste0(kinds, "_fill")]); line <- unlist(C[kinds])
  named <- if (is.null(names)) kinds else names
  ggplot(d) + geom_rect(aes(xmin = start, xmax = end, ymin = low, ymax = high, fill = what, colour = what), linewidth = 0.35) +
    geom_text(aes((start + end) / 2, mid, label = ifelse(is.na(label), "", label)), size = pt(TEXT), family = "Helvetica", colour = C$ink) +
    scale_fill_manual(values = setNames(fill, base::names(kinds)), labels = named) + scale_colour_manual(values = setNames(line, base::names(kinds)), labels = named) +
    scale_y_continuous(NULL, limits = c(0.45, n + 0.55), breaks = n:1, labels = paste(who, 0:(n - 1)), minor_breaks = NULL, expand = expansion(0)) +
    x + look() + theme(panel.grid.major.y = element_blank(), axis.ticks.y = element_blank()) +
    (if (is.null(names)) theme(legend.position = "none"))
}
VECTOR <- c(flow1 = "flow1", flow2 = "flow2", flow3 = "flow3", flow4 = "flow4")

FIGURES$`ring-time` <- list(height = 320, plot = function(d)
  lanes(d, VECTOR, "Host", across("Time (\u00b5s)", 500, 100, high = 560)))

FIGURES$order <- list(height = 320, plot = function(d)
  lanes(d, c(host = "host", VECTOR), "Host", across("Time (\u00b5s)", 700, 100, high = 730)))

FIGURES$`training-step` <- list(height = 480, plot = function(d) {
  kinds <- c(host = "host", tokens = "flow1", gradients = "flow2", small = "flow3", parameters = "flow4")
  lanes(d, kinds, "GPU", across("Time (\u00b5s)", 600, 100), "host",
        c("computes, or exchanges data within its server", "tokens for experts, and results", "gradients", "small messages at the end", "changed parameters")) +
    guides(fill = guide_legend(ncol = 1), colour = guide_legend(ncol = 1)) + ends
})

FIGURES$inference <- list(height = 560, plot = function(d) {
  kinds <- c(host = "host", tokens = "flow1", results = "flow2")
  words_of <- c("computes", "tokens to the experts", "results")
  marks <- c(182.504, 208.672, 234.84)
  a <- lanes(d, kinds, "GPU", across("", 200, 50, high = 240), "host", words_of) + moment(marks, "ink") + labs(title = "The whole run: prefill, then two tokens")
  one <- d[d$end > marks[1] & d$start < marks[2], ]
  one$start <- pmax(one$start, marks[1]); one$end <- pmin(one$end, marks[2])
  b <- lanes(one, kinds, "GPU", scale_x_continuous("Time (\u00b5s)", limits = marks[1:2], breaks = seq(185, 205, 5), expand = expansion(0)), "host") + labs(title = "The first decode step")
  stack(a + theme(axis.title.x = element_blank()), b)
})

FIGURES$alltoall <- list(height = 540, plot = function(d) {
  one <- function(name, title, last) {
    p <- d[d$panel == name, ]
    p <- p[order(p$to, p$source), ]
    p$high <- ave(p$bytes, p$to, FUN = cumsum) / 1e6; p$low <- p$high - p$bytes / 1e6
    p$who <- paste0("flow", p$source + 1)
    sums <- aggregate(high ~ to, p, max)
    g <- ggplot(p) + geom_rect(aes(xmin = low, xmax = high, ymin = 3.61 - to, ymax = 4.39 - to, fill = who, colour = who), linewidth = 0.35) +
      geom_text(aes((low + high) / 2, 4 - to, label = ifelse(high - low > 0.16, source, "")), size = pt(TEXT), family = "Helvetica", colour = C$ink) +
      boxes(if (last) sums else sums[1, ], aes(high, 4 - to, label = sprintf("%.1f", high)), hjust = -0.25, vjust = 0.5) +
      scale_fill_manual(values = setNames(unlist(C[paste0("flow", 1:4, "_fill")]), paste0("flow", 1:4))) +
      scale_colour_manual(values = setNames(unlist(C[paste0("flow", 1:4)]), paste0("flow", 1:4))) +
      scale_y_continuous(NULL, limits = c(0.45, 4.55), breaks = 4:1, labels = paste("Host", 0:3), minor_breaks = NULL, expand = expansion(0)) +
      across("Received (million bytes)", 3, 1, last = last, high = 3.5) + labs(title = title) + look() +
      theme(legend.position = "none", panel.grid.major.y = element_blank(), axis.ticks.y = element_blank())
    if (last) g else g + bare
  }
  stack(one("equal", "Equal parts", FALSE), one("popular", "Popular experts", TRUE))
})

# ---- Measured times ----

log_axis <- function(from, to, title = "Running time (seconds)")
  scale_y_log10(title, limits = 10^c(from, to), breaks = 10^(ceiling(from):floor(to)),
                minor_breaks = 10^(seq(ceiling(from), to, 1) + 0.5), labels = plain, expand = expansion(0))
MARKS <- c("OMNeT++" = 4, "ns-3" = 1, "ns-3, parallel" = 2, "Unison" = 0, "GeDES" = 1, "Days, multicore" = 17, "Days, CUDA" = 19)

FIGURES$`results-udp` <- list(height = 560, plot = function(d) {
  d$x <- match(d$load, sort(unique(d$load)))
  last <- d[d$x == max(d$x), ]
  last$y <- 10^apart(log10(last$seconds), 0.24)
  days <- d[!is.na(d$factor), ]
  ggplot(d, aes(x, seconds, group = program, colour = role)) +
    geom_line(aes(linetype = role), linewidth = LINE) +
    geom_point(aes(shape = program), size = POINT, stroke = 1.1) +
    boxes(days[days$role == "cpu", ], aes(x, seconds, label = times(factor)), vjust = -0.55) +
    boxes(days[days$role == "gpu", ], aes(x, seconds, label = times(factor)), vjust = 1.5) +
    geom_text(data = last, aes(x = max(x) + 0.48, y = y, label = program), hjust = 0, size = pt(TEXT), family = "Helvetica") +
    coord_cartesian(xlim = c(0.6, 4.4), expand = FALSE, clip = "off") +
    scale_colour_manual(values = c(other = C$other, cpu = C$cpu, gpu = C$gpu)) +
    scale_linetype_manual(values = c(other = "22", cpu = "solid", gpu = "solid")) +
    scale_shape_manual(values = MARKS) +
    scale_x_continuous("Offered load", breaks = 1:4, labels = paste(sort(unique(d$load)), "%")) +
    log_axis(-0.2, 4.6) + look() + theme(legend.position = "none", plot.margin = margin(4, 168, 4, 2))
})

FIGURES$`results-tcp` <- list(height = 620, plot = function(d) {
  programs <- unique(d$program)
  floor_s <- 0.1
  panel <- function(kind, last) {
    p <- d[d$traffic == kind, ]
    p$x <- match(p$program, programs)
    ran <- p[!is.na(p$seconds), ]
    ran$low <- floor_s; ran$high <- ran$seconds; ran$width <- 0.8
    ran$label <- paste0(secs(ran$seconds), ifelse(is.na(ran$factor), "", paste0("\n", times(ran$factor))))
    missing <- p[is.na(p$seconds), ]
    ggplot() + bars(ran) + boxes(ran, aes(x, seconds, label = label), vjust = -0.2) +
      (if (nrow(missing)) words(missing$x, 0.22, "not run", "quiet", hjust = 0.5)) +
      scale_x_continuous(NULL, breaks = seq_along(programs), labels = sub(", ", ",\n", programs), limits = c(0.45, 5.55), expand = expansion(0)) +
      log_axis(-1, 4.3) + labs(title = kind) + look() +
      theme(legend.position = "none", panel.grid.major.x = element_blank(),
            axis.text.x = if (last) element_text(lineheight = 0.95) else element_blank())
  }
  kinds <- unique(d$traffic)
  stack(panel(kinds[1], FALSE), panel(kinds[2], TRUE), titles = "collect")
})

ENGINES <- c(other = "Other simulator", cpu = "Days, multicore", gpu = "Days, CUDA")
no_x <- theme(panel.grid.major.x = element_blank(), axis.ticks.x = element_blank(), axis.text.x = element_text(lineheight = 0.95, margin = margin(t = 5)))

# Two curves, one of GeDES and one of our CUDA engine, by their role. The names bind each word to its curve.
against_gedes <- function() {
  both <- c(other = "GeDES", gpu = "Days, CUDA")
  list(scale_colour_manual(values = c(other = C$other, gpu = C$gpu), breaks = names(both), labels = both),
       scale_linetype_manual(values = c(other = "22", gpu = "solid"), breaks = names(both), labels = both),
       scale_shape_manual(values = c(other = 1, gpu = 19), breaks = names(both), labels = both))
}

# A panel for each simulator or two: three bars for a workload, and the factor of the faster engine.
workloads <- function(wide, high = 4.9) list(plot = function(d) {
  panel <- function(k) {
    p <- d[d$panel == k, ]
    key <- paste(p$sim, p$setting, p$workload)
    p$group <- match(key, unique(key))
    n <- max(p$group)
    p$x <- p$group + (match(p$role, names(ENGINES)) - 2) * 0.28
    p$low <- 0.1; p$high <- p$seconds; p$width <- 0.28
    one <- p[!duplicated(p$group), ]
    who <- paste(one$sim, one$setting, sep = "\n")
    runs <- rle(who)
    last <- cumsum(runs$lengths)
    # "128 GPUs" and the like stay on one line.
    fold <- function(s) gsub("~", " ", paste(strwrap(gsub("one ring", "one~ring", gsub(" (GPUs|model|of|to)\\b", "~\\1", s)), wide), collapse = "\n"))
    ggplot() + bars(p, names = ENGINES) +
      geom_vline(xintercept = head(last, -1) + 0.5, linetype = "22", colour = C$quiet, linewidth = 0.6) +
      boxes(p[!is.na(p$factor), ], aes(x, seconds, label = times(factor)), vjust = -0.25) +
      heads((last - runs$lengths + 1 + last) / 2, 10^(high - 0.1), runs$values, vjust = 1) +
      scale_x_continuous(NULL, breaks = one$group, labels = sapply(one$workload, fold), limits = c(0.5, n + 0.5), expand = expansion(0)) +
      log_axis(-1, high, "Time of the whole program (seconds)") + look() + no_x +
      theme(legend.position = if (k == 1) "top" else "none")
  }
  do.call(stack, c(lapply(unique(d$panel), panel), titles = "collect"))
})
FIGURES$`results-ai-htsim` <- c(workloads(15), height = 800)
FIGURES$`results-ai-simai` <- c(workloads(19), height = 1120)
FIGURES$`results-ai-large` <- c(workloads(21, high = 5.6), height = 460)

FIGURES$`results-iteration` <- list(height = 860, plot = function(d) {
  a <- d[d$panel == "compare", ]
  a$x <- seq_len(nrow(a)); a$width <- 0.7; a$low <- 0; a$high <- a$process / 3600
  a$label <- paste0(sprintf("%.1f h", a$high), ifelse(is.na(a$factor), "", paste0("\n", times(a$factor))))
  top <- ggplot() + bars(a) + boxes(a, aes(x, high, label = label), vjust = -0.15) +
    scale_x_continuous(NULL, breaks = a$x, labels = c("HPCC simulator,\none thread", "Days, multicore,\n20 threads", "Days, CUDA,\nthree GPUs"), limits = c(0.5, 3.5), expand = expansion(0)) +
    scale_y_continuous("Hours", limits = c(0, 64), breaks = seq(0, 60, 20), expand = expansion(0)) +
    labs(title = "The HPCC simulator and Days") + look() + no_x + theme(legend.position = "none")
  b <- d[d$panel == "runs", ]
  b <- b[order(b$computer != b$computer[1], b$role), ]
  b$x <- c(1, 2, 3, 4)
  parts <- rbind(data.frame(x = b$x, low = 0, high = b$simulation / 60, role = b$role),
                 data.frame(x = b$x, low = b$simulation / 60, high = b$process / 60, role = "rest"))
  parts$width <- 0.7
  low <- ggplot() + bars(parts, names = c(cpu = "multicore", gpu = "CUDA", rest = "rest of the program")) +
    geom_vline(xintercept = 2.5, linetype = "22", colour = C$quiet, linewidth = 0.6) +
    boxes(b, aes(x, process / 60, label = sprintf("%.0f min", process / 60)), vjust = -0.25) +
    heads(c(1.5, 3.5), 140, c("Server", "NVIDIA GB10")) +
    scale_x_continuous(NULL, breaks = b$x, labels = c("20 threads", "three GPUs", "20 threads", "one GPU"), limits = c(0.5, 4.5), expand = expansion(0)) +
    scale_y_continuous("Minutes", limits = c(0, 158), breaks = seq(0, 150, 50), expand = expansion(0)) +
    labs(title = "The four runs of Days") + look() + no_x
  stack(top, low)
})

FIGURES$`results-gpu` <- list(height = 800, plot = function(d) {
  u <- d[d$panel == "udp", ]
  u$x <- match(u$traffic, unique(u$traffic))
  ours <- u[u$role == "gpu", ]
  a <- ggplot(u, aes(x, seconds, colour = role, linetype = role, shape = role)) +
    geom_line(linewidth = LINE) + geom_point(size = POINT, stroke = 1.1) +
    boxes(ours, aes(x, seconds, label = times(factor)), vjust = 1.5) +
    against_gedes() +
    scale_x_continuous("Offered load", breaks = 1:4, labels = paste(unique(u$traffic), "%"), limits = c(0.6, 4.4), expand = expansion(0)) +
    log_axis(-1, 2) + labs(title = "UDP, 8,192 hosts") + look()
  b <- d[d$panel == "bars", ]
  b$x <- c(1, 2, 3.3, 4.3); b$width <- 0.8; b$low <- 0.1; b$high <- b$seconds
  b$label <- paste0(secs(b$seconds), ifelse(is.na(b$factor), "", paste0("\n", times(b$factor))))
  low <- ggplot() + bars(b) + boxes(b, aes(x, high, label = label), vjust = -0.2) +
    heads(c(1.5, 3.8), 56, c("TCP Reno, first phase", "Ring, 686 flows")) +
    geom_vline(xintercept = 2.65, linetype = "22", colour = C$quiet, linewidth = 0.6) +
    scale_x_continuous(NULL, breaks = b$x, labels = sub(", ", ",\n", b$program), limits = c(0.45, 4.85), expand = expansion(0)) +
    log_axis(-1, 2) + labs(title = "TCP and an AI network") + look() + no_x + theme(legend.position = "none")
  stack(a, low, titles = "collect")
})

FIGURES$`results-slower` <- list(height = 860, plot = function(d) {
  a <- d[d$panel == "cases", ]
  a$g <- match(a$case, unique(a$case))
  a$x <- a$g + (match(a$role, names(ENGINES)) - 2) * 0.28
  a$width <- 0.28; a$low <- 0; a$high <- a$value
  top <- ggplot() + bars(a, names = ENGINES) + boxes(a, aes(x, high, label = secs(value)), vjust = -0.25) +
    scale_x_continuous(NULL, breaks = 1:2, labels = c("Ring of 16 GPUs,\nagainst htsim", "64 senders to one receiver,\nagainst the HPCC simulator"), limits = c(0.5, 2.5), expand = expansion(0)) +
    scale_y_continuous("Seconds", limits = c(0, 24), breaks = seq(0, 20, 5), expand = expansion(0)) +
    look() + no_x
  w <- d[d$panel == "width", ]
  w <- w[order(w$case, w$x), ]
  ends <- w[w$x == max(w$x), ]
  ends$y <- apart(ends$value, 0.14)
  low <- ggplot(w, aes(x, value, group = case)) +
    geom_hline(yintercept = 1, colour = C$ink, linewidth = LINE * 0.7, linetype = "22") +
    geom_line(colour = C$gpu, linewidth = LINE) + geom_point(aes(shape = case), colour = C$gpu, size = POINT, stroke = 1.1) +
    scale_shape_manual(values = c("M5 Max" = 15, "RTX 4000 Ada" = 19, "GB10" = 17)) +
    heads(600, 1.5, "the GPU is faster", "gpu", hjust = 0) + heads(24400, 0.13, "the multicore engine is faster", "cpu", hjust = 1) +
    geom_text(data = ends, aes(x = 25600, y = y, label = case), hjust = 0, size = pt(TEXT), family = "Helvetica", colour = C$gpu) +
    coord_cartesian(xlim = c(0, 25000), ylim = c(0, 1.65), expand = FALSE, clip = "off") +
    scale_x_continuous("Hosts and ports with events in a round", breaks = seq(0, 20000, 5000), labels = plain) +
    scale_y_continuous("Speed of the GPU\n(multicore engine = 1)", breaks = seq(0, 1.5, 0.5)) +
    look() + theme(legend.position = "none", plot.margin = margin(14, 150, 6, 2))
  stack(top, low, heights = c(1, 1))
})

FIGURES$speedups <- list(height = 540, plot = function(d) {
  best <- tapply(d$factor, d$sim, max)
  order <- names(sort(best))
  d$y <- match(d$sim, order)
  kinds <- c(general = "general traffic", ai = "AI workload")
  d$kind <- ifelse(d$group == "ai", "ai", "general")
  ggplot(d, aes(factor, y, colour = role, shape = kind)) +
    geom_vline(xintercept = 1, colour = C$ink, linewidth = LINE * 0.7, linetype = "22") +
    geom_point(size = POINT, stroke = 1.3) +
    scale_colour_manual(values = c(cpu = C$cpu, gpu = C$gpu), labels = c("multicore engine", "CUDA engine")) +
    scale_shape_manual(values = c(general = 1, ai = 17), breaks = names(kinds), labels = kinds) +
    scale_y_continuous(NULL, breaks = seq_along(order), labels = sub(" with ns-3", "", order), limits = c(0.4, length(order) + 0.6), minor_breaks = NULL, expand = expansion(0)) +
    scale_x_log10("How many times as fast Days is", limits = c(0.8, 6500), breaks = 10^(0:3), minor_breaks = NULL, labels = plain, expand = expansion(0)) +
    look() + theme(legend.box = "vertical", legend.box.just = "left", legend.spacing.y = unit(0, "pt"), axis.title.y = element_blank()) +
    guides(colour = guide_legend(order = 1), shape = guide_legend(order = 2, override.aes = list(colour = C$ink)))
})

FIGURES$`why-delay` <- list(height = 420, plot = function(d) {
  ours <- d[d$role == "gpu", ]
  one <- d[d$role == "other", ][4, ]
  ggplot(d, aes(us, seconds, colour = role, linetype = role, shape = role)) +
    geom_line(linewidth = LINE) + geom_point(size = POINT, stroke = 1.1) +
    boxes(rbind(ours, one), aes(us, seconds, label = sprintf("%.1f s", seconds)), vjust = -0.55) +
    against_gedes() +
    scale_x_continuous("Delay of a link (\u00b5s)", limits = c(0, 11), breaks = seq(0, 10, 2), expand = expansion(0)) +
    scale_y_continuous("Running time (seconds)", limits = c(0, 24), breaks = seq(0, 20, 5), expand = expansion(0)) + look()
})

FIGURES$`why-threads` <- list(height = 440, plot = function(d) {
  shown <- d[d$threads %in% c(1, 4, 24, 48), ]
  ggplot(d, aes(threads, seconds)) +
    geom_path(data = data.frame(threads = c(1, 48), seconds = d$seconds[1] / c(1, 48)), colour = C$quiet, linetype = "22", linewidth = LINE * 0.7) +
    heads(21, 0.85, "n threads, n times as fast", "quiet", hjust = 1) +
    geom_line(colour = C$cpu, linewidth = LINE) + geom_point(colour = C$cpu, size = POINT, shape = 17) +
    boxes(shown, aes(threads, seconds, label = sprintf("%.1f s", seconds)), vjust = -0.7) +
    scale_x_log10("Threads", limits = c(0.8, 62), breaks = c(1, 2, 4, 8, 16, 24, 48), minor_breaks = NULL, expand = expansion(0)) +
    log_axis(-0.3, 2) + look() + theme(plot.margin = margin(14, 6, 6, 2))
})

FIGURES$`method-finish` <- list(height = 660, plot = function(d) {
  d$y <- rev(seq_len(nrow(d)))
  d$label <- sub("training iteration", "iteration", sub(", 128 GPUs", "", sub(" model", "", d$workload)))
  ggplot(d) + geom_segment(aes(x = 0, xend = percent, y = y, yend = y), colour = C$other, linewidth = LINE) +
    geom_point(aes(percent, y), colour = C$other, size = POINT) +
    scale_y_continuous(NULL, breaks = d$y, labels = paste0(d$sim, ": ", d$label), minor_breaks = NULL, limits = c(0.4, nrow(d) + 0.6), expand = expansion(0)) +
    scale_x_continuous("Days ends earlier by (%)", limits = c(0, 10), breaks = seq(0, 10, 2), minor_breaks = NULL, expand = expansion(0)) + look() + theme(plot.margin = margin(6, 16, 6, 2))
})

FIGURES$`method-nspy` <- list(height = 440, plot = function(d) {
  key <- paste(d$traffic, d$hosts)
  d$g <- match(key, unique(key))
  d$x <- d$g + ifelse(d$role == "other", -0.2, 0.2); d$width <- 0.4; d$low <- 0; d$high <- d$seconds
  one <- d[d$role == "other", ]
  ggplot() + bars(d, names = c(other = "ns-3", rest = "ns.py")) +
    scale_x_continuous(NULL, breaks = one$g, labels = paste0(one$traffic, ",\n", one$hosts, " hosts"), limits = c(0.5, 4.5), expand = expansion(0)) +
    boxes(d[d$role == "rest", ], aes(x, high, label = times(seconds / one$seconds)), vjust = -0.25) +
    scale_y_continuous("Running time (seconds)", limits = c(0, 7), breaks = seq(0, 6, 2), expand = expansion(0)) + look() + no_x
})

FIGURES$`gpu-round` <- list(height = 400, plot = function(d) {
  d$k <- d$events / 1000
  ggplot(d) + geom_ribbon(aes(k, ymin = 0, ymax = fixed), fill = C$rest_fill) + geom_ribbon(aes(k, ymin = fixed, ymax = us), fill = C$gpu_fill) +
    geom_line(aes(k, us), colour = C$gpu, linewidth = LINE) +
    geom_point(data = d[2:3, ], aes(k, us), colour = C$gpu, size = POINT) +
    boxes(d[2:3, ], aes(k, us, label = sprintf("%.0f \u00b5s", us)), hjust = c(0.2, 0.5), vjust = -0.6) +
    words(100, 27, "the round itself", hjust = 0.5) + words(165, 80, "its events", hjust = 0.5) +
    across("Events in a round (thousands)", 200, 50) + up("Time of a round (\u00b5s)", 200, 50) + look() + ends
})

wanted <- commandArgs(TRUE)
for (name in if (length(wanted)) wanted else names(FIGURES)) draw(name, FIGURES[[name]]$height, FIGURES[[name]]$plot)
