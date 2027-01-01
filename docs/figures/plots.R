# All data plots: Rscript figures/plots.R [NAME...]. Each reads data/NAME.csv, which plots.py and
# ../data/generate.mjs write.

source(file.path(dirname(sub("^--file=", "", grep("^--file=", commandArgs(FALSE), value = TRUE))), "theme.R"))
FIGURES <- list()

# ---- Transport ----

FIGURES$dcqcn <- list(height = 800, plot = function(d) {
  part <- function(name) d[d$series == name, ]
  rate <- part("rate")
  end <- max(rate$ms)
  time <- function(last = FALSE)
    scale_x_continuous(name = if (last) "Time (ms)", breaks = seq(0, 0.8, 0.2), limits = c(0, 0.84), expand = expansion(c(0, 0.01)))
  bare <- theme(axis.text.x = element_blank(), axis.title.x = element_blank())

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
    look() + theme(legend.position = "none", plot.margin = margin(14, 142, 6, 2))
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

wanted <- commandArgs(TRUE)
for (name in if (length(wanted)) wanted else names(FIGURES)) draw(name, FIGURES[[name]]$height, FIGURES[[name]]$plot)
