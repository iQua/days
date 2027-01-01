# All data plots: Rscript figures/plots.R [NAME...]. Each reads data/NAME.csv, which runs.py writes.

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

wanted <- commandArgs(TRUE)
for (name in if (length(wanted)) wanted else names(FIGURES)) draw(name, FIGURES[[name]]$height, FIGURES[[name]]$plot)
