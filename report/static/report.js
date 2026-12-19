"use strict";

const byId = (id) => document.getElementById(id);
const show = (id, value) => {
  byId(id).textContent = value ?? "—";
};
const { settings, deadline, budget } = JSON.parse(byId("data").textContent);
const calendars = JSON.parse(byId("calendars").textContent);
const design = byId("design").elements;
const cursor = byId("cursor");
const profile = byId("profile");
const horizon = byId("horizon");
const palette = getComputedStyle(document.documentElement);
const color = (name) => palette.getPropertyValue("--" + name).trim();
const percent = new Intl.NumberFormat("en", { style: "percent", maximumFractionDigits: 2 });
const small = new Intl.NumberFormat("en", { style: "percent", maximumSignificantDigits: 3 });
function pct(x) {
  if (x == null) return "—";
  if (x > 0.9999 && x < 1) return ">99.99%";
  if (x > 0 && x < 0.000001) return (x * 100).toExponential(2) + "%";
  if (x && Math.abs(x) < 0.001) return small.format(x);
  return percent.format(x);
}
const number = (x) => (x == null ? "—" : x > 0 && x < 0.005 ? "<0.01" : x.toFixed(2));
const sum = (values) => values.reduce((a, b) => a + b, 0);
let current;
let mode = "finish";
const position = { round: deadline, saving: 10 };

Chart.defaults.color = color("muted");
Chart.defaults.font.family = getComputedStyle(document.body).fontFamily;
Chart.defaults.animation = false;
Chart.defaults.maintainAspectRatio = false;
Chart.defaults.plugins.legend.display = false;
Chart.defaults.interaction.mode = "index";
Chart.defaults.interaction.intersect = false;
const axis = { grid: { display: false }, ticks: { maxRotation: 0, maxTicksLimit: 9 } };

const curve = new Chart(byId("curve"), {
  type: "line",
  data: { datasets: [] },
  options: {
    scales: {
      x: axis,
      y: { min: 0, max: 1, ticks: { callback: pct, maxTicksLimit: 6 } },
    },
    elements: {
      point: {
        radius: (ctx) => (ctx.datasetIndex < 2 && ctx.dataIndex === cursor.valueAsNumber ? 4.5 : 0),
        borderColor: "#fff",
        borderWidth: 1.5,
      },
    },
    plugins: {
      tooltip: {
        callbacks: {
          title: ([item]) => `${byId("cursor-label").textContent} ${item.label}`,
          label: (item) => item.dataset.label + " · " + pct(item.parsed.y),
        },
      },
    },
    onClick(event, _, chart) {
      cursor.value = chart.scales.x.getValueForPixel(event.x);
      readRound();
    },
  },
  plugins: [
    {
      id: "cursor",
      afterDatasetsDraw({ ctx, chartArea, scales }) {
        const x = scales.x.getPixelForValue(cursor.valueAsNumber);
        ctx.save();
        ctx.strokeStyle = color("ink");
        ctx.globalAlpha = 0.5;
        ctx.setLineDash([3, 4]);
        ctx.beginPath();
        ctx.moveTo(x, chartArea.top);
        ctx.lineTo(x, chartArea.bottom);
        ctx.stroke();
        ctx.restore();
      },
    },
  ],
});

function plot() {
  const { curves, approval, profiles } = current;
  const saving = mode === "save";
  const approve = mode === "approve";
  const suffix = { finish: "", approve: "_approval", save: "_saving" }[mode];
  // At zero allowance the fixed schedule needs at most m + 1 − d rounds.
  const last = Math.max(...profiles.map((p) => (p.minimum ? p.panel + 1 - p.minimum : 0)));
  cursor.max = last;
  cursor.value = saving ? position.saving : position.round;
  const series = (label, key, tone, options = {}) => ({
    label,
    data: options.hidden ? [] : curves[key + suffix].slice(0, last + 1),
    stepped: saving ? "after" : "before",
    clip: 6,
    borderColor: color(tone),
    backgroundColor: color(tone),
    borderWidth: 2.5,
    ...options,
  });
  const name = saving ? "Paired saving" : "Adaptive";
  curve.data.labels = Array.from({ length: last + 1 }, (_, r) => r);
  curve.data.datasets = [
    series(name, "adaptive", "teal"),
    series("Fixed", "fixed", "rust", { borderDash: [7, 4], hidden: saving }),
    series("Log upper", "fastest", "tint", { fill: 3, borderWidth: 0 }),
    series("Log lower", "slowest", "tint", { borderWidth: 0 }),
  ];
  curve.options.scales.y.max = approve && approval ? approval : 1;
  byId("fixed-line").hidden = byId("table-fixed").hidden = saving;
  byId("peak").hidden = byId("peak-note").hidden = saving;
  byId("inspect").hidden = mode !== "finish" || byId("inspect").disabled;
  show("series-name", name);
  show("table-adaptive", name);
  show("threshold", saving ? "At least" : "Round");
  show(
    "plot-title",
    { finish: "Completion", approve: "Approval among all draws", save: "Rounds saved" }[mode],
  );
  show("cursor-label", saving ? "Save at least" : "Round");
  readRound();
  if (byId("curve-values").open) curveTable();
}

function curveTable() {
  const body = document.querySelector("#curve-values tbody");
  const [adaptive, fixed, fast, slow] = curve.data.datasets;
  body.replaceChildren();
  for (const r of curve.data.labels) {
    const row = body.insertRow();
    const head = document.createElement("th");
    head.scope = "row";
    head.textContent = r;
    row.append(head);
    for (const series of [fixed, adaptive, slow, fast]) {
      if (!series.hidden) row.insertCell().textContent = pct(series.data[r]);
    }
    if (mode !== "save") row.insertCell().textContent = current.peak[r];
  }
}

function readRound() {
  const r = cursor.valueAsNumber;
  const [adaptive, fixed, fast, slow] = curve.data.datasets;
  const saving = mode === "save";
  position[saving ? "saving" : "round"] = r;
  show("round", r);
  const plural = r === 1 ? "round" : "rounds";
  show(
    "question",
    saving
      ? `Saving at least ${r} ${plural}`
      : `${mode === "approve" ? "Approved" : "Finished"} by round ${r}`,
  );
  show("reading", pct(adaptive.data[r]));
  let interpretation = saving
    ? "of draws save this many rounds or more when we compare both schedules on the same answers."
    : `of draws under adaptive review, compared with ${pct(fixed.data[r])} under fixed review.`;
  if (mode === "approve") {
    interpretation += current.approval
      ? ` By this round, adaptive review delivers ${pct(adaptive.data[r] / current.approval)} of its eventual approvals.`
      : " No draw approves in this setting.";
  }
  if (mode === "finish") interpretation += " Both verdicts count.";
  show("interpretation", interpretation);
  const lo = pct(slow.data[r]);
  const hi = pct(fast.data[r]);
  const lead = saving ? 0 : slow.data[r] - fixed.data[r];
  show("bounds", lo === hi ? lo : `${lo} to ${hi}`);
  show(
    "lead",
    lead >= 0.0001
      ? `The lower bound exceeds fixed review by ${(100 * lead).toFixed(2)} percentage points.`
      : "",
  );
  curve.update();
}

function finishGap(c) {
  const gaps = c.slowest.map((lo, r) => lo - c.fixed[r]);
  const largest = Math.max(...gaps);
  const round = gaps.indexOf(largest);
  const inspect = byId("inspect");
  inspect.disabled = largest <= 0;
  inspect.value = round;
  show("inspect", `Largest lead from logs · round ${round} →`);
  inspect.title = "Largest gap between the lower completion bound and fixed review";
}

function showSavings(s) {
  show("yes", "Approvals " + number(s.approval_contribution));
  show("no", "Retentions " + number(s.retention_contribution));
  byId("part").parentElement.hidden = !s.rounds_saved;
  byId("part").style.width =
    (s.rounds_saved ? (100 * s.approval_contribution) / s.rounds_saved : 0) + "%";
  const unchanged =
    s.zero_saving === 1
      ? " One pair never saves a round."
      : s.zero_saving
        ? ` ${s.zero_saving} pairs never save a round.`
        : "";
  show(
    "strict",
    `These are contributions per draw. Adaptive review saves at least one round on ${pct(s.strict_saving)} of draws.` +
      unchanged,
  );
  const lo = number(s.fixed_rounds - s.slowest_rounds);
  const hi = number(s.fixed_rounds - s.fastest_rounds);
  show(
    "log-saving",
    lo === hi
      ? "The serial log alone gives the same mean saving to this precision."
      : `The log alone puts mean savings between ${lo} and ${hi} rounds.`,
  );
}

function showApprovals(s) {
  show(
    "target",
    s.fixed_match == null
      ? "No draw approves in this setting, so there are no approval times to compare."
      : `Adaptive review approves ${pct(s.adaptive_approval_by_deadline)} of all draws by round ${deadline}. Fixed review first reaches that share in round ${s.fixed_match}.`,
  );
  byId("quantiles").hidden = s.fixed_match == null;
  for (const p of [50, 90]) {
    for (const k of ["fixed", "adaptive"]) show(k + p, s[k + "_approval_p" + p]);
  }
}

function setProfiles(profiles) {
  const options = profiles
    .filter((p) => p.minimum > 0)
    .map(
      (p) =>
        new Option(
          `Panel ${p.panel} · minimum ${p.minimum} · ${p.cases} ${p.cases === 1 ? "pair" : "pairs"}`,
          `${p.panel}/${p.minimum}`,
        ),
    );
  profile.replaceChildren(...options);
  byId("calendar").hidden = profile.hidden = !options.length;
  if (options.length) selectProfile();
  else show("scope", "All decisions are constant. No slots are required.");
}

function selectSetting(s) {
  current = s;
  design.group.value = s.group;
  design.variant.value = s.direction === "reversed" ? "reversed" : String(s.budget);
  for (const input of design.variant) {
    input.disabled = input.parentElement.hidden =
      input.value !== "reversed" &&
      !settings.some((x) => x.group === s.group && x.budget === +input.value);
  }
  const panel = Number.isInteger(s.panel) ? s.panel : number(s.panel);
  show(
    "context",
    `${s.cases} pairs · ${s.census} census ${s.census === 1 ? "panel" : "panels"} · Mean panel ${panel} · Gain ${pct(s.gain)}`,
  );
  show("fixed", number(s.fixed_rounds));
  show("adaptive", number(s.adaptive_rounds));
  show("saved", number(s.rounds_saved));
  show(
    "reduction",
    s.reduction == null ? "No review needed" : pct(s.reduction) + " of fixed rounds",
  );
  show("bill-label", `Mean ${s.unit}s bought`);
  show("bill", number(s.labels));
  show("unit", s.unit === "score" ? "Two scores per segment" : "Per draw, either schedule");
  show("approval", pct(s.approval));
  finishGap(s.curves);
  showSavings(s);
  showApprovals(s);
  setProfiles(s.profiles);
  plot();

  for (const button of document.querySelectorAll("[data-index]")) {
    button.setAttribute("aria-pressed", String(settings[button.dataset.index] === s));
  }
  byId("policy").value = s.group;
  showPolicy();
}
const slots = new Chart(byId("slots"), {
  type: "bar",
  data: {
    datasets: [
      { label: "One deadline", backgroundColor: color("teal") },
      { label: "Extra slots", backgroundColor: color("pale") },
    ],
  },
  options: {
    scales: { x: { ...axis, stacked: true }, y: { stacked: true, ticks: { precision: 0 } } },
  },
});

function selectProfile() {
  const [m, d] = profile.value.split("/").map(Number);
  horizon.max = calendars[profile.value].peaks.length;
  horizon.value = Math.ceil(horizon.max * 0.75);
  show(
    "scope",
    `${current.title} · limit ${current.budget}, ${current.direction} direction. The shortest decisive prefix has ${d} of ${m} units. Protecting a deadline keeps all reviews that met it with unlimited capacity on time. No extra spending is allowed.`,
  );
  show("guarantee", `With unlimited capacity the worst case still takes ${horizon.max} rounds.`);
  showCalendar();
}

function showCalendar() {
  const { peaks, targets, joint } = calendars[profile.value];
  const h = horizon.valueAsNumber;
  const one = targets[h - 1];
  const every = peaks.slice(0, h);
  show("h", h);
  slots.data.labels = one.map((_, i) => i + 1);
  slots.data.datasets[0].data = one;
  slots.data.datasets[1].data = every.map((v, i) => v - one[i]);
  slots.update();
  const full = sum(every);
  const target = sum(one);
  show("booked", `${full} → ${target}`);
  show(
    "tradeoff",
    full === target
      ? `Both plans require ${full} slots through round ${h}.`
      : `Preserving every finish takes ${full} slots. Protecting only round ${h} frees ${full - target} of them. Earlier finishes may slip.`,
  );
  show(
    "joint",
    joint[h - 1] == null
      ? ""
      : `Protecting rounds ${deadline} and ${h} together takes ${joint[h - 1]} slots.`,
  );
  show("one", "One deadline · " + one.join(", "));
  show("every", "Every finish · " + every.join(", "));
}

function showMatrix() {
  const key = byId("measure").value;
  const [format, meaning] = {
    rounds_saved: [number, "Mean fixed rounds minus mean adaptive rounds, paired on each draw."],
    reduction: [pct, "Mean rounds saved divided by mean fixed rounds."],
    strict_saving: [pct, "Probability of saving at least one feedback round."],
    labels: [
      number,
      "Expected labels, votes or published scores per draw. Both schedules pay the same bill.",
    ],
    approval: [
      pct,
      "Probability that the challenger clears the test. Larger panels change the test.",
    ],
    adaptive_approval_by_deadline: [
      pct,
      `Probability of approving by round ${deadline} under adaptive review.`,
    ],
    fixed_match: [
      (x) => x ?? "—",
      `First fixed round matching adaptive approval by round ${deadline}.`,
    ],
    gain: [
      pct,
      "Net wins per test row, jointly scored segment or battle. Reversal changes the sign.",
    ],
  }[key];
  show("meaning", meaning);
  const values = settings.map((s) => s[key]).filter((x) => x != null);
  const min = Math.min(...values);
  const range = Math.max(...values) - min;
  for (const cell of document.querySelectorAll("#matrix button")) {
    const s = settings[cell.dataset.index];
    const x = s[key];
    cell.textContent = format(x);
    cell.setAttribute("aria-label", `${s.title}, ${s.budget} ${s.direction}, ${cell.textContent}`);
    cell.style.setProperty("--shade", x == null || !range ? 0 : (x - min) / range);
  }
}

function showPolicy() {
  const group = byId("policy").value;
  for (const table of document.querySelectorAll("[data-group]")) {
    table.hidden = table.dataset.group !== group;
  }
  const { unit } = settings.find((s) => s.group === group);
  show(
    "price",
    unit === "score"
      ? "One slot holds a segment pair. Cost counts published scores, two per pair."
      : `Each slot costs one ${unit} when used.`,
  );
}

function reference(group) {
  return settings.find(
    (s) => s.group === group && s.budget === budget && s.direction === "original",
  );
}

byId("design").addEventListener("change", () => {
  const group = settings.filter((s) => s.group === design.group.value);
  const v = design.variant.value;
  const choice = group.find((s) =>
    v === "reversed" ? s.direction === v : s.direction === "original" && s.budget === +v,
  );
  selectSetting(choice ?? reference(design.group.value));
});

for (const radio of document.querySelectorAll("[name=mode]")) {
  radio.addEventListener("change", () => {
    mode = radio.value;
    plot();
  });
}
byId("inspect").addEventListener("click", (event) => {
  cursor.value = event.currentTarget.value;
  readRound();
  cursor.focus();
});
byId("curve-values").addEventListener("toggle", (event) => {
  if (event.target.open) curveTable();
});
cursor.addEventListener("input", readRound);
profile.addEventListener("change", selectProfile);
horizon.addEventListener("input", showCalendar);
byId("measure").addEventListener("change", showMatrix);
byId("policy").addEventListener("change", (event) => {
  selectSetting(reference(event.target.value));
});
for (const button of document.querySelectorAll("[data-index]")) {
  button.addEventListener("click", () => {
    // A cell for a particular outcome should open the corresponding curve.
    const key = button.closest("#matrix") ? byId("measure").value : "";
    const selected = settings[button.dataset.index];
    if (["approval", "fixed_match", "adaptive_approval_by_deadline"].includes(key)) {
      mode = "approve";
      position.round =
        { approval: selected.budget, fixed_match: selected.fixed_match }[key] ?? deadline;
    } else if (key === "strict_saving") {
      mode = "save";
      position.saving = 1;
    } else {
      mode = "finish";
      position.round = deadline;
    }
    document.querySelector(`[name=mode][value="${mode}"]`).checked = true;
    selectSetting(selected);
    byId("timing").focus({ preventScroll: true });
    byId("timing").scrollIntoView();
  });
}
showMatrix();
selectSetting(reference(design.group.value));
