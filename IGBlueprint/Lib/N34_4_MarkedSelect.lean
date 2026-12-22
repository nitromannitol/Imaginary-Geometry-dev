import IGBlueprint.Lib.N34_4_MarkedCand
import IGBlueprint.Lib.N34_4_MarkedLens
import IGBlueprint.Lib.N34_4_SampleWalls
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_8NameSelect
import IGBlueprint.Lib.N24_2_StopObs
import Batteries.Tactic.OpenPrivate

/-!
# Node 34.4: the chart code of the marked lens is a measurable function of the walls
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open private wall_dense closure_arc walls_of_wall wall_of_walls line_bound far_path line_isClosed
  not_packed_line from IGBlueprint.Lib.N29_8NameSelect
open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N29_8

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

local instance : LocallyCompactSpace Dm :=
  (isClosed_closure.isLocallyClosed.inter
    isOpen_compl_singleton.isLocallyClosed).locallyCompactSpace

local instance : LocallyCompactSpace Om :=
  (isOpen_ne_fun continuous_fst continuous_snd : IsOpen {p : Dm × Dm | p.1 ≠ p.2}).locallyCompactSpace

local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
local instance : PolishSpace H := N1_1.isOpen_H.polishSpace

local instance : MeasurableSpace C(Dm, ℂ) := borel _
local instance : BorelSpace C(Dm, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(Om, ℝ) := borel _
local instance : BorelSpace C(Om, ℝ) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(unitInterval, ℂ) := borel _
local instance : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace BankMap := borel _
local instance : BorelSpace BankMap := ⟨rfl⟩

/-! ### The code of the two walls -/

private lemma continuous_deck (j : ℤ) : Continuous (deck j) := by
  unfold deck
  fun_prop

/-- A measurable reading of the logarithmic path of a sample ray at rational times. -/
private lemma exists_rayCode : ∃ Y : Ray → ℚ → ℂ, Measurable Y ∧
    ∀ γ, SampleRay γ → ∀ q : ℚ, Y γ q = Ray.logPath ⊤ γ (q : ℝ) := by
  choose M hM hMe using fun q : ℚ => N29_2.exists_measurable_tipLog_at (q : ℝ)
  refine ⟨fun γ q => M q (N29_8.rayLimit γ),
    measurable_pi_iff.2 fun q => (hM q).comp N29_8.measurable_rayLimit, ?_⟩
  rintro γ ⟨e, rfl, hg, ht, hU, hX, hne⟩ q
  change M q (N29_8.rayLimit e.sequence) = _
  rw [N29_8.rayLimit_sequence ht hU hX, hMe q e hg (hne _)]
  have h := N29_1.logPath_sequence ht 0 (q : ℝ)
  rw [← Lib.PlaneTurn.sequence_addIndex, N25_1.addIndex_zero] at h
  rw [h]
  simp [deck]

private lemma exists_code (k : ℝ) (e : Side) : ∃ Y : Walls → Code, Measurable Y ∧
    ∀ d : Walls, SampleRay d.1 → SampleRay d.2 → ∀ q : ℚ,
      (Y d).1 q = (incidentPair k d e).1.pos (q : ℝ) ∧
        (Y d).2 q = (incidentPair k d e).2.pos (q : ℝ) := by
  obtain ⟨Y, hY, hYe⟩ := exists_rayCode
  have hd : ∀ j : ℤ, Measurable fun γ : Ray => fun q : ℚ => deck j (Y γ q) := fun j =>
    measurable_pi_iff.2 fun q =>
      (continuous_deck j).measurable.comp ((measurable_pi_iff.1 hY q))
  cases e
  · refine ⟨fun d => (fun q => deck 0 (Y d.1 q), fun q => deck 1 (Y d.2 q)),
      ((hd 0).comp measurable_fst).prodMk ((hd 1).comp measurable_snd), fun d h1 h2 q => ?_⟩
    exact ⟨congrArg (deck 0) (hYe _ h1 q), congrArg (deck 1) (hYe _ h2 q)⟩
  · refine ⟨fun d => (fun q => deck 0 (Y d.2 q), fun q => deck 0 (Y d.1 q)),
      ((hd 0).comp measurable_snd).prodMk ((hd 0).comp measurable_fst), fun d h1 h2 q => ?_⟩
    exact ⟨congrArg (deck 0) (hYe _ h2 q), congrArg (deck 0) (hYe _ h1 q)⟩

private lemma walls_arg (k : ℝ) (d : Walls) (e : Side) :
    (incidentPair k d e).1.arg =
        logSecants (incidentPair k d e).1.I (incidentPair k d e).1.pos ∧
      (incidentPair k d e).2.arg =
        logSecants (incidentPair k d e).2.I (incidentPair k d e).2.pos := by
  cases e <;> exact ⟨rfl, rfl⟩

/-! ### A lens gives a candidate -/

private lemma lens_cand {a c : Passage} (ha : a.line) (hc : c.line)
    (haarg : a.arg = logSecants a.I a.pos) (hcarg : c.arg = logSecants c.I c.pos) {l : Lens}
    (hl : l.incident a c) (hcal : l.calibrated a c) (hsc : l.scaled) {v : ℂ} (hv : v ∈ l.physical)
    {y : Code} (hy : ∀ q : ℚ, y.1 q = a.pos (q : ℝ)) (hy' : ∀ q : ℚ, y.2 q = c.pos (q : ℝ)) :
    ∃ (i : ℕ) (r : Raw2), Cand2 i v y (mk r.1) r.2.1 r.2.2.1 r.2.2.2 := by
  have hpa := properLine_of_line ha
  have hpc := properLine_of_line hc
  have hlv := hl.1
  have hlv' := hlv
  obtain ⟨⟨-, -, hb0, -, -⟩, hmaps, hcont, hbij, hpair⟩ := hlv'
  have hLd := liftMap_diff hlv
  have hwalls := hl.2.2
  have hD : ∀ z : Dm, pt (z : ℂ) ∈ closure half := fun z => (bd z).2
  let f : BankMap := ⟨fun b => l.chart b.1, continuousOn_iff_continuous_domRestrict.1 hcont⟩
  have hf : Function.Injective f := fun b b' h => Subtype.ext (hbij.injOn b.2 b'.2 h)
  have hentry : l.entry = f p0 := rfl
  have hexit : l.exit = f pInf := rfl
  have hbank : ∀ s : Side, bank l.chart s = f '' (wallPt '' s.ray) := by
    intro s
    unfold bank Side.physicalRay
    rw [image_image, image_image]
    rfl
  have hpr : (Curve.ofFun (packedPath a.pos)).precedes (f p0) (f pInf) := by
    have h := hwalls.1
    rwa [packedLine_eq] at h
  have hpl : (Curve.ofFun (packedPath c.pos)).precedes (f p0) (f pInf) := by
    have h := hwalls.2.1
    rwa [packedLine_eq] at h
  have hor : ((Curve.ofFun (packedPath a.pos)).between (f p0) (f pInf)).openTrace =
      f '' (wallPt '' Side.right.ray) := by
    have h := hwalls.2.2.1
    rwa [packedLine_eq, hbank] at h
  have hol : ((Curve.ofFun (packedPath c.pos)).between (f p0) (f pInf)).openTrace =
      f '' (wallPt '' Side.left.ray) := by
    have h := hwalls.2.2.2
    rwa [packedLine_eq, hbank] at h
  obtain ⟨σ1, τ1, hR⟩ := wall_of_walls hpa hf hpr hor
  obtain ⟨σ2, τ2, hL⟩ := wall_of_walls hpc hf hpl hol
  -- the finite values of the chart
  have hrange : ∀ z : Dm, l.chart (pt (z : ℂ)) ∈ range packed := by
    intro z
    by_cases hz : 0 < (z : ℂ).im
    · have hzH : (z : ℂ) ∈ H := hz
      obtain ⟨w, -, hw⟩ := hmaps (mem_image_of_mem pt hzH)
      exact ⟨w, hw⟩
    · have him : (z : ℂ).im = 0 := by
        have h : (z : ℂ) ∈ closure {u : ℂ | 0 < u.im} := z.2.1
        rw [Complex.closure_setOfPred_lt_im] at h
        exact le_antisymm (not_lt.1 hz) h
      have hzr : ((z : ℂ).re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have hre : (z : ℂ).re ≠ 0 := by
        intro h
        rw [h, Complex.ofReal_zero] at hzr
        exact z.2.2 hzr.symm
      have key : ∀ (s : Side) (u : ℝ → ℂ), N29_1.ProperLine u →
          ∀ σ τ, N29_8.Wall f s (packedPath u) σ τ → 0 < s.sign * (z : ℂ).re →
          l.chart (pt (z : ℂ)) ∈ range packed := by
        intro s u hu σ τ hw hsx
        have h := (walls_of_wall hu hf hw).2
        have facts := curve_facts (line_facts hu).1 (line_facts hu).2
        have hw' := hw
        obtain ⟨h0, h01, h1, e0, e1, -, -⟩ := hw'
        rw [← e0, ← e1, facts.2.2.2.2 σ ⟨h0, h01.le.trans h1⟩ τ ⟨h0.trans h01.le, h1⟩ h01] at h
        have hmem : f (wallPt (z : ℂ).re) ∈ packedPath u '' Ioo σ τ :=
          h.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ (show (z : ℂ).re ∈ s.ray from hsx))
        obtain ⟨t, ht, htx⟩ := hmem
        have ht0 : 0 < t := h0.trans_lt ht.1
        have ht1 : t < 1 := ht.2.trans_le h1
        refine ⟨u (logit t), ?_⟩
        have e : l.chart (pt (z : ℂ)) = f (wallPt (z : ℂ).re) := by
          show l.chart (pt (z : ℂ)) = l.chart (pt (((z : ℂ).re : ℝ) : ℂ))
          rw [hzr]
        rw [e, ← htx, packed_eq]
        unfold packedPath phi
        rw [ite_eq_right (not_le.2 ht0), ite_eq_right (not_le.2 ht1)]
      rcases lt_or_gt_of_ne hre with h | h
      · exact key .left c.pos hpc σ2 τ2 hL (by simpa [Side.sign] using h)
      · exact key .right a.pos hpa σ1 τ1 hR (by simpa [Side.sign] using h)
  have hpk : ∀ z : Dm, l.chart (pt (z : ℂ)) = packed (l.liftMap z) := by
    intro z
    obtain ⟨w, hw⟩ := hrange z
    have e : l.liftMap z = w := by
      show unpack (l.chart (pt (z : ℂ))) = w
      rw [← hw, unpack_packed]
    rw [e, hw]
  -- the lift on the punctured closed half plane
  have hLc : Continuous fun z : Dm => l.liftMap z := by
    have hg : Continuous fun z : Dm => pt (dia (l.liftMap z)) := by
      have e : (fun z : Dm => pt (dia (l.liftMap z))) = fun z => f (bd z) := by
        funext z
        rw [← packed_eq, ← hpk]
        rfl
      rw [e]
      exact f.continuous.comp continuous_bd
    have hd : Continuous fun z : Dm => dia (l.liftMap z) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff).2 hg
    have h := continuousOn_diaInv.comp_continuous hd fun z => dia_mem _
    exact h.congr fun z => diaInv_dia _
  let L : C(Dm, ℂ) := ⟨fun z => l.liftMap z, hLc⟩
  have hTc : Continuous fun q : Om => l.turn q.1.1 q.1.2 := by
    have h := hpair.1
    refine h.comp_continuous (f := fun q : Om => ((q.1.1 : ℂ), (q.1.2 : ℂ))) (by fun_prop)
      fun q => ?_
    exact ⟨q.1.1.2, q.1.2.2, fun e => q.2 (Subtype.ext e)⟩
  let T : C(Om, ℝ) := ⟨fun q => l.turn q.1.1 q.1.2, hTc⟩
  -- the mark
  obtain ⟨i, hi⟩ : ∃ i, sInf {j | planeList j ∈ l.physical} = i := ⟨_, rfl⟩
  have hmark : ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList i := by
    have h := hsc
    unfold Lens.scaled at h
    dsimp only at h
    rwa [hi] at h
  obtain ⟨zm, hzm, hnm, hpm⟩ := hmark
  let mark : H := ⟨zm, hzm⟩
  -- the given point
  obtain ⟨u1, hu1, hu1v⟩ := hv
  obtain ⟨zv, hzv, hzvL⟩ := hLd.2.2.2 hu1
  have hgap : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨w, -, e⟩ := hl.2.1
    rw [e]
    exact connectedComponentIn_subset _ _
  have hzdom : l.liftMap zm ∈ points l.dom := hLd.2.2.1 hzm
  -- the height
  obtain ⟨Ma, hMa⟩ := line_bound hpa
  obtain ⟨Mc, hMc⟩ := line_bound hpc
  obtain ⟨N, hN⟩ := exists_nat_gt (max Ma Mc)
  have hup : ∀ t, ∀ r : ℝ, (N : ℝ) ≤ r → a.pos t ≠ r * Complex.I := by
    intro t r hr h
    have hre : (a.pos t).re = 0 := by rw [h]; simp
    have him : (a.pos t).im = r := by rw [h]; simp
    have := (le_abs_self _).trans (hMa t hre)
    have := le_max_left Ma Mc
    linarith
  have hdown : ∀ t, ∀ r : ℝ, r ≤ -(N : ℝ) → c.pos t ≠ r * Complex.I := by
    intro t r hr h
    have hre : (c.pos t).re = 0 := by rw [h]; simp
    have him : (c.pos t).im = r := by rw [h]; simp
    have := (neg_le_abs _).trans (hMc t hre)
    have := le_max_right Ma Mc
    linarith
  obtain ⟨up, up0, up1, upoff⟩ := far_path (line_isClosed hpa) (z := l.liftMap zm) (l := atTop)
    (hgap hzdom).1 (S := Ici (N : ℝ)) ordConnected_Ici (Ici_mem_atTop _)
    (by rintro r hr ⟨t, ht⟩; exact hup t r hr ht) (N := (N : ℝ)) self_mem_Ici
  obtain ⟨down, down0, down1, downoff⟩ := far_path (line_isClosed hpc) (z := l.liftMap zm)
    (l := atBot) (hgap hzdom).2 (S := Iic (-(N : ℝ))) ordConnected_Iic (Iic_mem_atBot _)
    (by rintro r hr ⟨t, ht⟩; exact hdown t r hr ht) (N := -(N : ℝ)) self_mem_Iic
  -- the four times of the marked wall points
  have htime : ∀ (s : Side) (u : ℝ → ℂ), N29_1.ProperLine u → ∀ σ τ,
      N29_8.Wall f s (packedPath u) σ τ → ∀ (x : ℝ) (hx : x ≠ 0), 0 < s.sign * x →
      l.liftMap x ∈ range u := by
    intro s u hu σ τ hw x hx hsx
    have hE := (line_facts hu).1
    have h := closure_arc hE hw.1 hw.2.2.1 (wall_dense hE hw hsx)
    obtain ⟨t, -, ht⟩ := h
    have e : f (wallPt x) = packed (l.liftMap x) := hpk (rayPt x hx)
    exact not_packed_line (ht.trans e)
  have hsr : ∀ x : ℝ, 0 < x → 0 < Side.right.sign * x := fun x hx => by simpa [Side.sign] using hx
  have hsl : ∀ x : ℝ, x < 0 → 0 < Side.left.sign * x := fun x hx => by simpa [Side.sign] using hx
  obtain ⟨s1, hs1⟩ := htime .right a.pos hpa _ _ hR 1 one_ne_zero (hsr 1 one_pos)
  obtain ⟨s2, hs2⟩ := htime .right a.pos hpa _ _ hR 2 two_ne_zero (hsr 2 two_pos)
  obtain ⟨t1, ht1⟩ := htime .left c.pos hpc _ _ hL (-2) (neg_ne_zero.2 two_ne_zero)
    (hsl (-2) (by norm_num))
  obtain ⟨t2, ht2⟩ := htime .left c.pos hpc _ _ hL (-1) (neg_ne_zero.2 one_ne_zero)
    (hsl (-1) (by norm_num))
  have hLinj : ∀ (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0), l.liftMap x = l.liftMap y → x = y := by
    intro x y hx hy h
    have h1 : f (bd (rayPt x hx)) = f (bd (rayPt y hy)) := by
      change l.chart (pt (x : ℂ)) = l.chart (pt (y : ℂ))
      rw [show l.chart (pt (x : ℂ)) = packed (l.liftMap x) from hpk (rayPt x hx),
        show l.chart (pt (y : ℂ)) = packed (l.liftMap y) from hpk (rayPt y hy), h]
    exact Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hf h1)))
  have hturn : ∀ (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0), x ≠ y →
      l.turn x y = l.turn y x := by
    intro x y hx hy hxy
    exact (hpair.2 x (real_mem_dm hx) y (real_mem_dm hy)
      fun h => hxy (Complex.ofReal_injective h)).2
  have hsec : ∀ (s : Side) (b : Passage), b.line → b.arg = logSecants b.I b.pos →
      l.agrees b s → ∀ (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0), x ∈ s.ray → y ∈ s.ray → x ≠ y →
      ∀ s0 t0 : ℝ, b.pos s0 = l.liftMap x → b.pos t0 = l.liftMap y →
      secantAt b.pos (min s0 t0) (max s0 t0) = l.turn x y + s.select π 0 := by
    intro s b hb hbarg hag x y hx hy hxs hys hxy s0 t0 h0 h1
    have hpb := properLine_of_line hb
    have hspec := N29_1.logSecants_spec hpb
    have hbA : b.arg = logSecants univ b.pos := by rw [hbarg, hb.1]
    rw [← hbA] at hspec
    have hne : s0 ≠ t0 := fun h => hxy (hLinj x y hx hy (by rw [← h0, ← h1, h]))
    rw [secantAt_eq hspec.1 (fun t _ => hspec.2 t) (min_lt_max.2 hne)]
    have hI : ∀ r : ℝ, r ∈ b.I := fun r => by rw [hb.1]; trivial
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact hag s0 (hI _) t0 (hI _) h x hxs y hys h0.symm h1.symm
    · rw [min_eq_right h.le, max_eq_left h.le, hturn x y hx hy hxy]
      exact hag t0 (hI _) s0 (hI _) h y hys x hxs h1.symm h0.symm
  refine ⟨i, ((⟨a.pos, hpa.cont⟩, f, L, T, ((σ1, τ1), (σ2, τ2)), mark, N, up, down),
    ⟨c.pos, hpc.cont⟩, ⟨zv, hzv⟩, ((s1, s2), (t1, t2))), ?_⟩
  refine
    { code := fun q => (hy q).symm
      codeu := fun q => (hy' q).symm
      inj := hf
      hol := ?_
      val := fun z => hpk z
      turn := fun q => ?_
      symm := fun q => ?_
      right := hR
      left := hL
      mark_norm := hnm
      mark_val := hpm
      first := fun j hj z h => ?_
      off := fun z t h => ?_
      offu := fun z t h => ?_
      ray_up := hup
      ray_down := hdown
      up0 := up0
      up1 := by
        change up 1 = ((N : ℝ) : ℂ) * Complex.I
        exact up1
      up_off := fun s t h => upoff s ⟨t, h.symm⟩
      down0 := down0
      down1 := down1
      down_off := fun s t h => downoff s ⟨t, h.symm⟩
      point := ?_
      r1 := hs1
      r2 := hs2
      rs := ?_
      l1 := ht1
      l2 := ht2
      ls := ?_ }
  · refine hLd.1.congr fun z hz => ?_
    show upperVal (L.comp ⟨inD, continuous_inD⟩) z = l.liftMap z
    unfold upperVal
    rw [dite_eq_left hz]
    rfl
  · have h := hpair.2 q.1.1 q.1.1.2 q.1.2 q.1.2.2 fun e => q.2 (Subtype.ext e)
    exact h.1.2
  · exact (hpair.2 q.1.1 q.1.1.2 q.1.2 q.1.2.2 fun e => q.2 (Subtype.ext e)).2
  · have hmem : planeList j ∈ l.physical := ⟨l.liftMap z, hLd.2.2.1 z.2, h⟩
    have : i ≤ j := hi ▸ Nat.sInf_le hmem
    exact absurd hj (not_lt.2 this)
  · have h1 := connectedComponentIn_subset _ _ ((hgap (hLd.2.2.1 z.2)).1.exists.choose_spec)
    exact h1 ⟨t, h.symm⟩
  · have h1 := connectedComponentIn_subset _ _ ((hgap (hLd.2.2.1 z.2)).2.exists.choose_spec)
    exact h1 ⟨t, h.symm⟩
  · change Complex.exp (l.liftMap zv) = v
    rw [hzvL]
    exact hu1v
  · have h := hsec .right a ha haarg hcal.1 1 2 one_ne_zero two_ne_zero
      (hsr 1 one_pos) (hsr 2 two_pos) (by norm_num) s1 s2 hs1 hs2
    exact h.trans (by rw [show Side.right.select π (0 : ℝ) = 0 from rfl, add_zero]; rfl)
  · have h := hsec .left c hc hcarg hcal.2 (-2) (-1) (neg_ne_zero.2 two_ne_zero)
      (neg_ne_zero.2 one_ne_zero) (hsl (-2) (by norm_num)) (hsl (-1) (by norm_num))
      (by norm_num) t1 t2 ht1 ht2
    exact h.trans (by rw [show Side.left.select π (0 : ℝ) = π from rfl]; rfl)

/-! ### The window, the chart and the argument read from a candidate -/

/-- The candidate set over the code, the name being one of the coordinates. -/
private def Sel (v : ℂ) : Set (Code × (ℕ × Raw2)) :=
  {a | Cand2 a.2.1 v a.1 (mk a.2.2.1) a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2}

private lemma measurableSet_sel (v : ℂ) : MeasurableSet (Sel v) := by
  have e : Sel v = ⋃ i : ℕ, (fun a : Code × (ℕ × Raw2) => a.2.1) ⁻¹' {i} ∩
      (fun a : Code × (ℕ × Raw2) => (a.1, a.2.2)) ⁻¹' {b : Code × Raw2 |
        Cand2 i v b.1 (mk b.2.1) b.2.2.1 b.2.2.2.1 b.2.2.2.2} := by
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_eq_left']
    rfl
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton i)
  · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (measurableSet_cand2 i v)

private def qball (b : ℕ × ℕ) : Set ℂ :=
  Metric.ball (TopologicalSpace.denseSeq ℂ b.1) (1 / ((b.2 : ℝ) + 1))

private def hpt (n : ℕ) : H :=
  haveI : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  TopologicalSpace.denseSeq H n

/-- The Borel test for a rational ball to lie in the domain. -/
private def Inside (b : ℕ × ℕ) (w : Wit) : Prop :=
  (∃ n, w.L (inD (hpt n)) ∈ qball b) ∧
    ∀ (x : ℚ) (hx : ((x : ℝ)) ≠ 0), w.L (rayPt x hx) ∉ qball b

private def room (w : Wit) : Window :=
  ⟨⋃ b ∈ {b | Inside b w}, qball b, isOpen_biUnion fun _ _ => Metric.isOpen_ball⟩

private def arg0 (w : Wit) : ℂ → ℂ := fun z =>
  if h : z ∈ closure H \ {0} then w.L ⟨z, h⟩ else unpack (fillChart w.f (pt z))

private lemma exists_cqball {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ b : ℕ × ℕ, z ∈ qball b ∧ closure (qball b) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hr
  refine ⟨(m, n), hm, Metric.closure_ball_subset_closedBall.trans fun w hw => hεU ?_⟩
  rw [Metric.mem_ball]
  have h1 := dist_triangle w (TopologicalSpace.denseSeq ℂ m) z
  rw [dist_comm (TopologicalSpace.denseSeq ℂ m)] at h1
  rw [Metric.mem_closedBall] at hw
  linarith

private lemma measurable_room {α : Type} [MeasurableSpace α] (w : α → Wit)
    (h : ∀ b, MeasurableSet {a | Inside b (w a)}) : Measurable fun a => room (w a) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have key : ∀ a, U ⊆ points (room (w a)) ↔ ∀ b' : ℕ × ℕ, closure (qball b') ⊆ U →
      ∃ F : Finset (ℕ × ℕ), (∀ b ∈ F, Inside b (w a)) ∧ closure (qball b') ⊆ ⋃ b ∈ F, qball b := by
    intro a
    change U ⊆ (⋃ b ∈ {b | Inside b (w a)}, qball b) ↔ _
    constructor
    · intro hsub b' hb'
      have hc : IsCompact (closure (qball b')) := Metric.isBounded_ball.isCompact_closure
      obtain ⟨I, hI, hIf, hcov⟩ := hc.elim_finite_subcover_image (b := {b | Inside b (w a)})
        (c := qball) (fun _ _ => Metric.isOpen_ball) (hb'.trans hsub)
      refine ⟨hIf.toFinset, fun b hb => hI (hIf.mem_toFinset.1 hb), ?_⟩
      simpa only [Set.Finite.mem_toFinset] using hcov
    · intro H' z hz
      obtain ⟨b', hz', hb'⟩ := exists_cqball hU hz
      obtain ⟨F, hF, hcov⟩ := H' b' hb'
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (hcov (subset_closure hz'))
      exact mem_iUnion₂.2 ⟨b, hF b hb, hzb⟩
  have e : (fun a => room (w a)) ⁻¹' {V : Window | (U \ points V).Nonempty}
      = {a | U ⊆ points (room (w a))}ᶜ := by
    ext a
    exact diff_nonempty
  rw [e]
  refine MeasurableSet.compl ?_
  simp only [key, setOf_forall]
  refine MeasurableSet.iInter fun b' => MeasurableSet.iInter fun _ => ?_
  simp only [setOf_exists, setOf_and]
  refine MeasurableSet.iUnion fun F => MeasurableSet.inter ?_ (MeasurableSet.const _)
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => h b

private def readCode (v : ℂ) (a : Code × (ℕ × Raw2)) : Window × SphereMap × ℝ :=
  if a ∈ Sel v then
    (room (mk a.2.2.1),
      (fun x => if x ∈ closure half then fillChart (mk a.2.2.1).f x else pole),
      argRead (arg0 (mk a.2.2.1)) ((mk a.2.2.1).T pr) Complex.I)
  else (Classical.epsilon fun _ : Lens => False).chartCode

private lemma measurable_readCode (v : ℂ) : Measurable (readCode v) := by
  have hS := measurableSet_sel v
  unfold readCode
  refine Measurable.ite hS (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) measurable_const
  · refine measurable_room (fun a : Code × (ℕ × Raw2) => mk a.2.2.1) fun b => ?_
    have mL : Continuous fun a : Code × (ℕ × Raw2) => a.2.2.1.2.2.1 := by fun_prop
    have hev : ∀ z : Dm, Measurable fun a : Code × (ℕ × Raw2) => (mk a.2.2.1).L z :=
      fun z => ((continuous_eval_const z).comp mL).measurable
    have hb : MeasurableSet (qball b) := Metric.isOpen_ball.measurableSet
    unfold Inside
    simp only [setOf_and, setOf_exists, setOf_forall]
    refine MeasurableSet.inter (MeasurableSet.iUnion fun n => hev _ hb)
      (MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx => (hev _ hb).compl)
  · refine measurable_pi_iff.2 fun x => ?_
    by_cases hx : x ∈ closure half
    · have e : (fun a : Code × (ℕ × Raw2) => if x ∈ closure half then
          fillChart (mk a.2.2.1).f x else pole) = fun a => (mk a.2.2.1).f ⟨x, hx⟩ :=
        funext fun a => by rw [ite_eq_left hx, fill_at _ hx]
      rw [e]
      have c : Continuous fun a : Code × (ℕ × Raw2) => a.2.2.1.2.1 := by fun_prop
      exact ((continuous_eval_const (⟨x, hx⟩ : BankDomain)).comp c).measurable
    · simp only [ite_eq_right hx]
      exact measurable_const
  · have mL : Continuous fun a : Code × (ℕ × Raw2) => a.2.2.1.2.2.1 := by fun_prop
    have mT : Continuous fun a : Code × (ℕ × Raw2) => a.2.2.1.2.2.2.1 := by fun_prop
    have hI : Complex.I ∈ H := by
      show 0 < Complex.I.im
      simp
    refine measurable_argRead (f := fun a : Code × (ℕ × Raw2) => arg0 (mk a.2.2.1))
      (c := fun a => (mk a.2.2.1).T pr) (fun z hz => ?_)
      ((continuous_eval_const pr).comp mT).measurable hI
    have e : (fun a : Code × (ℕ × Raw2) => arg0 (mk a.2.2.1) z) = fun a => a.2.2.1.2.2.1 ⟨z, hz⟩ :=
      funext fun a => dite_eq_left hz
    rw [e]
    exact ((continuous_eval_const (⟨z, hz⟩ : Dm)).comp mL).measurable

/-! ### A candidate gives a lens -/

private lemma cand_lens {a c : Passage} (ha : a.line) (hc : c.line)
    (haarg : a.arg = logSecants a.I a.pos) (hcarg : c.arg = logSecants c.I c.pos) {v : ℂ}
    {r : Code × (ℕ × Raw2)} (hr : r ∈ Sel v) (hy : ∀ q : ℚ, r.1.1 q = a.pos (q : ℝ))
    (hy' : ∀ q : ℚ, r.1.2 q = c.pos (q : ℝ)) :
    ∃ m : Lens, m.incident a c ∧ m.calibrated a c ∧ m.scaled ∧ v ∈ m.physical ∧
      m.chartCode = readCode v r := by
  have hw : Cand2 r.2.1 v r.1 (mk r.2.2.1) r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 := hr
  obtain ⟨i, hi⟩ : ∃ i, r.2.1 = i := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, mk r.2.2.1 = w := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u, r.2.2.2.1 = u := ⟨_, rfl⟩
  obtain ⟨zv, hzvd⟩ : ∃ z, r.2.2.2.2.1 = z := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, r.2.2.2.2.2 = t := ⟨_, rfl⟩
  rw [hi, hwd, hud, hzvd, htd] at hw
  have hpa := properLine_of_line ha
  have hpc := properLine_of_line hc
  have hva : (w.v : ℝ → ℂ) = a.pos :=
    Rat.denseRange_cast.equalizer w.v.continuous hpa.cont
      (funext fun q => (hw.code q).trans (hy q))
  have hvc : (u : ℝ → ℂ) = c.pos :=
    Rat.denseRange_cast.equalizer u.continuous hpc.cont
      (funext fun q => (hw.codeu q).trans (hy' q))
  have hR : N29_8.Wall w.f .right (packedPath a.pos) w.walls.1.1 w.walls.1.2 := hva ▸ hw.right
  have hL : N29_8.Wall w.f .left (packedPath c.pos) w.walls.2.1 w.walls.2.2 := hvc ▸ hw.left
  let L : ℂ → ℂ := fun z => if h : z ∈ closure H \ {0} then w.L ⟨z, h⟩ else 0
  have hLD : ∀ z : Dm, L z = w.L z := fun z => dite_eq_left z.2
  have hLH : ∀ z : H, L z = w.L (inD z) := fun z => hLD (inD z)
  have hHD : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => (inD ⟨z, hz⟩).2
  let g : SphereMap := fillChart w.f
  have hg : ∀ z : Dm, g (pt (z : ℂ)) = packed (w.L z) := fun z =>
    (fill_at w.f (bd z).2).trans (hw.val z)
  have hgH : ∀ z ∈ H, g (pt z) = packed (L z) := fun z hz => by
    rw [hg ⟨z, hHD z hz⟩, ← hLD]
  have hLinj : ∀ z z' : Dm, w.L z = w.L z' → z = z' := by
    intro z z' h
    have h1 : w.f (bd z) = w.f (bd z') := by rw [hw.val, hw.val, h]
    have h2 := congrArg Subtype.val (hw.inj h1)
    exact Subtype.ext (OnePoint.coe_injective h2)
  have hLinjH : InjOn L H := by
    intro z hz z' hz' h
    have h' : w.L ⟨z, hHD z hz⟩ = w.L ⟨z', hHD z' hz'⟩ := by
      rw [← hLD, ← hLD]
      exact h
    exact congrArg Subtype.val (hLinj _ _ h')
  have hLd : DifferentiableOn ℂ L H := by
    refine hw.hol.congr fun z hz => ?_
    unfold upperVal
    rw [dite_eq_left hz]
    exact hLH ⟨z, hz⟩
  have hHo : IsOpen H := N1_1.isOpen_H
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  let V : Set ℂ := L '' H
  have hVo : IsOpen V := by
    rcases (hLd.analyticOnNhd hHo).is_constant_or_isOpen hHc with ⟨k, hk⟩ | hop
    · have hI1 : Complex.I ∈ H := by
        show 0 < Complex.I.im
        simp
      have hI2 : 2 * Complex.I ∈ H := by
        show 0 < (2 * Complex.I).im
        simp
      have h := hLinjH hI1 hI2 ((hk _ hI1).trans (hk _ hI2).symm)
      have := congrArg Complex.im h
      simp at this
    · exact hop H Subset.rfl hHo
  have hVc : IsPreconnected V := hHc.image L hLd.continuousOn
  have hVne : V.Nonempty := ⟨L w.mark, mem_image_of_mem _ w.mark.2⟩
  let T : ℂ → ℂ → ℝ := fun z z' =>
    if h : z ∈ closure H \ {0} ∧ z' ∈ closure H \ {0} ∧ z ≠ z' then
      w.T ⟨(⟨z, h.1⟩, ⟨z', h.2.1⟩), fun e => h.2.2 (congrArg Subtype.val e)⟩
    else 0
  let m : Lens := ⟨⟨V, hVo⟩, g, T⟩
  have hmV : points m.dom = V := rfl
  have hmlift : ∀ z : Dm, m.liftMap z = w.L z := by
    intro z
    show unpack (g (pt (z : ℂ))) = w.L z
    rw [hg, unpack_packed]
  have hmliftH : ∀ z ∈ H, m.liftMap z = L z := fun z hz => by
    rw [hmlift ⟨z, hHD z hz⟩, ← hLD]
  have hF : ∀ z ∈ H, (pt ∘ unpack ∘ g) (pt z) = pt (L z) := by
    intro z hz
    show pt (unpack (g (pt z))) = pt (L z)
    rw [hgH z hz, unpack_packed]
  have hptV : onSphere m.dom = pt '' V := rfl
  have hhalf : half = pt '' H := rfl
  have hbij0 : BijOn (pt ∘ unpack ∘ g) half (onSphere m.dom) := by
    rw [hptV, hhalf]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hF z hz]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
      rw [hF z hz, hF z' hz'] at h
      rw [hLinjH hz hz' (OnePoint.coe_injective h)]
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, mem_image_of_mem _ hz, hF z hz⟩
  have hnear : ∀ z ∈ H, (pt ∘ unpack ∘ g) ∘ pt =ᶠ[𝓝 z] fun u => pt (L u) := fun z hz => by
    filter_upwards [hHo.mem_nhds hz] with u hu
    exact hF u hu
  have hunif : IsUniformization (pt ∘ unpack ∘ g) half (onSphere m.dom) := by
    refine ⟨⟨N1_1.isOpen_half, ?_⟩, ⟨?_, ?_⟩, hbij0, ?_, ?_⟩
    · rw [hhalf]
      exact ⟨⟨pt w.mark, mem_image_of_mem _ w.mark.2⟩,
        hHc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rw [hptV]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
    · rw [hptV]
      exact ⟨hVne.image _, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
      refine (ContinuousAt.congr ?_ (hnear z hz).symm)
      exact OnePoint.continuous_coe.continuousAt.comp
        (hLd.differentiableAt (hHo.mem_nhds hz)).continuousAt
    · rintro z ⟨u, hu, e⟩ -
      obtain rfl : u = z := OnePoint.coe_injective e
      refine (hLd.differentiableAt (hHo.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds hu] with x hx
      show value ((pt ∘ unpack ∘ g) (pt x)) = L x
      rw [hF x hx]
      rfl
  have himage : g '' half = packed '' V := by
    rw [hhalf, image_image]
    show (fun z => g (pt z)) '' H = packed '' (L '' H)
    rw [image_image]
    exact image_congr hgH
  have hgc : ContinuousOn g (closure half) := fill_cont w.f
  have himage' : g '' closure half = closure (packed '' V) := by
    refine Subset.antisymm ?_ ?_
    · rw [← himage]
      exact hgc.image_closure
    · rw [← himage]
      exact closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hgc).isClosed
  have hmvalid : m.valid := by
    refine ⟨hunif, ?_, hgc, ⟨?_, fill_inj hw.inj, ?_⟩, ?_, ?_⟩
    · rintro x hx
      change g x ∈ packed '' V
      rw [← himage]
      exact mem_image_of_mem _ hx
    · intro x hx
      change g x ∈ closure (packed '' V)
      rw [← himage']
      exact mem_image_of_mem _ hx
    · change SurjOn g (closure half) (closure (packed '' V))
      rw [← himage']
      exact surjOn_image _ _
    · have h1 : ContinuousOn (Function.uncurry T)
          {z : ℂ × ℂ | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : ({z : ℂ × ℂ | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧
              z.1 ≠ z.2}).domRestrict (Function.uncurry T) =
            fun z => w.T ⟨(⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2.1⟩),
              fun e => z.2.2.2 (congrArg Subtype.val e)⟩ := by
          funext z
          exact dite_eq_left z.2
        rw [e]
        refine w.T.continuous.comp ?_
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
        · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      exact h1
    · intro z hz z' hz' hzz
      have hT : T z z' = w.T ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩ :=
        dite_eq_left ⟨hz, hz', hzz⟩
      have hT' : T z' z = w.T ⟨(⟨z', hz'⟩, ⟨z, hz⟩),
          fun e => hzz (congrArg Subtype.val e).symm⟩ :=
        dite_eq_left ⟨hz', hz, hzz.symm⟩
      change ArgOf (T z z') ((m.liftMap z' - m.liftMap z) / (z' - z)) ∧ T z z' = T z' z
      rw [hmlift ⟨z, hz⟩, hmlift ⟨z', hz'⟩, hT, hT']
      refine ⟨⟨?_, hw.turn ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩⟩,
        hw.symm ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩⟩
      refine div_ne_zero (sub_ne_zero.2 fun h => hzz ?_) (sub_ne_zero.2 hzz.symm)
      exact congrArg Subtype.val (hLinj _ _ h).symm
  -- the domain is a component of the gap
  let z1 := L w.mark
  have hz1 : z1 ∈ V := mem_image_of_mem _ w.mark.2
  have hz1w : z1 = w.L (inD w.mark) := hLH w.mark
  have hoffa : V ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
    exact hw.off ⟨z, hz⟩ s (by rw [← hLH, congrFun hva s]; exact hs.symm)
  have hoffc : V ⊆ (range c.pos)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
    exact hw.offu ⟨z, hz⟩ s (by rw [← hLH, congrFun hvc s]; exact hs.symm)
  have hfar : ∀ {R : Set ℂ}, V ⊆ Rᶜ → ∀ {l : Filter ℝ} {S : Set ℝ}, S.OrdConnected →
      (∀ᶠ y in l, y ∈ S) → (∀ y ∈ S, (y : ℂ) * Complex.I ∉ R) → ∀ N ∈ S,
      ∀ p : C(unitInterval, ℂ), p 0 = z1 → p 1 = N * Complex.I → (∀ s, p s ∉ R) →
      ∀ z ∈ V, ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn Rᶜ (y * Complex.I) := by
    intro R hVR l S hS hSl hoff N hN p p0' p1 hp z hz
    have hpath : (N : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ z1 := by
      refine (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p0'⟩ ?_ ⟨1, p1⟩
      rintro _ ⟨s, rfl⟩
      exact hp s
    have hzc : z ∈ connectedComponentIn Rᶜ z1 :=
      hVc.subset_connectedComponentIn hz1 hVR hz
    filter_upwards [hSl] with y hy
    have hseg : IsPreconnected ((fun r : ℝ => (r : ℂ) * Complex.I) '' S) :=
      hS.isPreconnected.image _
        (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.I).continuousOn
    have hsub : (fun r : ℝ => (r : ℂ) * Complex.I) '' S ⊆ Rᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hoff r hr
    have hy'' : (y : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ ((N : ℂ) * Complex.I) :=
      hseg.subset_connectedComponentIn (mem_image_of_mem _ hN) hsub (mem_image_of_mem _ hy)
    rw [← connectedComponentIn_eq hpath] at hy''
    rw [← connectedComponentIn_eq hy'']
    exact hzc
  have habove : V ⊆ a.above := fun z hz => by
    refine hfar hoffa (S := Ici (w.height : ℝ)) ordConnected_Ici (Ici_mem_atTop _) ?_
      (w.height : ℝ) self_mem_Ici w.up (hw.up0.trans hz1w.symm) ?_ ?_ z hz
    · rintro r hr ⟨s, hs⟩
      exact hw.ray_up s r hr (by rw [congrFun hva s]; exact hs)
    · simpa using hw.up1
    · rintro s ⟨q, hq⟩
      exact hw.up_off s q (by rw [congrFun hva q]; exact hq.symm)
  have hbelow : V ⊆ c.below := fun z hz => by
    refine hfar hoffc (S := Iic (-(w.height : ℝ))) ordConnected_Iic (Iic_mem_atBot _) ?_
      (-(w.height : ℝ)) self_mem_Iic w.down (hw.down0.trans hz1w.symm) hw.down1 ?_ z hz
    · rintro r hr ⟨s, hs⟩
      exact hw.ray_down s r hr (by rw [congrFun hvc s]; exact hs)
    · rintro s ⟨q, hq⟩
      exact hw.down_off s q (by rw [congrFun hvc q]; exact hq.symm)
  have hVG : V ⊆ a.gapRegion c := fun z hz => ⟨habove hz, hbelow hz⟩
  have hGa : a.gapRegion c ⊆ (range a.pos)ᶜ := fun z hz =>
    connectedComponentIn_subset _ _ hz.1.exists.choose_spec
  have hGc : a.gapRegion c ⊆ (range c.pos)ᶜ := fun z hz =>
    connectedComponentIn_subset _ _ hz.2.exists.choose_spec
  have hpcont : Continuous packed := by
    have e : packed = fun z => pt (dia z) := funext packed_eq
    rw [e]
    exact OnePoint.continuous_coe.comp continuous_dia
  have hmemg : ∀ z ∈ closure V, packed z ∈ g '' closure half := fun z hz => by
    rw [himage']
    exact map_mem_closure hpcont hz fun x hx => mem_image_of_mem _ hx
  have hcomp : IsComp (a.gapRegion c) V := by
    refine ⟨z1, hVG hz1, Subset.antisymm (hVc.subset_connectedComponentIn hz1 hVG) ?_⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
      ⟨z1, mem_connectedComponentIn (hVG hz1), hz1⟩ ?_
    rintro z ⟨hzcl, hzC⟩
    have hzG : z ∈ a.gapRegion c := connectedComponentIn_subset _ _ hzC
    obtain ⟨x, hx, hxz⟩ := hmemg z hzcl
    have hend : x = pole ∨ x = pt 0 → z ∈ range a.pos := by
      intro h
      have e0 := hR.2.2.2.1
      have e1 := hR.2.2.2.2.1
      rcases h with rfl | rfl
      · have : g pole = packedPath a.pos w.walls.1.2 :=
          (fill_at w.f N17_2Chart.pole_mem).trans e1.symm
        exact not_packed_line (this.symm.trans hxz)
      · have : g (pt 0) = packedPath a.pos w.walls.1.1 :=
          (fill_at w.f p0.2).trans e0.symm
        exact not_packed_line (this.symm.trans hxz)
    rw [N29_5.closure_half] at hx
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · exact absurd (hend (Or.inl rfl)) (hGa hzG)
    rcases lt_or_eq_of_le (show 0 ≤ q.im from hq) with him | him
    · have hqH : q ∈ H := him
      rw [hgH q hqH] at hxz
      have e := congrArg unpack hxz
      rw [unpack_packed, unpack_packed] at e
      exact ⟨q, hqH, e⟩
    have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [← him])
    rcases eq_or_ne q.re 0 with hre | hre
    · rw [hre, Complex.ofReal_zero] at hqr
      exact absurd (hend (Or.inr (by rw [← hqr]))) (hGa hzG)
    have hgx : g (pt q) = w.f (wallPt q.re) := by
      have h : pt q = (wallPt q.re).1 := by
        change pt q = pt (q.re : ℂ)
        rw [hqr]
      rw [h]
      exact fill_at w.f (wallPt q.re).2
    rw [hgx] at hxz
    have key : ∀ (s : Side) (d : ℝ → ℂ), N29_1.ProperLine d → ∀ σ τ,
        N29_8.Wall w.f s (packedPath d) σ τ → 0 < s.sign * q.re → z ∈ range d := by
      intro s d hd σ τ hwall hsx
      have hE := (line_facts hd).1
      have h := closure_arc hE hwall.1 hwall.2.2.1 (wall_dense hE hwall hsx)
      rw [hxz] at h
      obtain ⟨s', -, hs'⟩ := h
      exact not_packed_line hs'
    rcases lt_or_gt_of_ne hre with h | h
    · exact absurd (key .left c.pos hpc _ _ hL (by simpa [Side.sign] using h)) (hGc hzG)
    · exact absurd (key .right a.pos hpa _ _ hR (by simpa [Side.sign] using h)) (hGa hzG)
  -- the walls
  have hwalls : m.walls a.packedLine c.packedLine := by
    have hentry : m.entry = w.f p0 := fill_at w.f p0.2
    have hexit : m.exit = w.f pInf := fill_at w.f N17_2Chart.pole_mem
    have hbank : ∀ s : Side, bank m.chart s = w.f '' (wallPt '' s.ray) := by
      intro s
      unfold bank Side.physicalRay
      rw [image_image, image_image]
      exact image_congr fun x _ => fill_at w.f (wallPt x).2
    have h1 := walls_of_wall hpa hw.inj hR
    have h2 := walls_of_wall hpc hw.inj hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [packedLine_eq, hentry, hexit]
      exact h1.1
    · rw [packedLine_eq, hentry, hexit]
      exact h2.1
    · rw [packedLine_eq, hentry, hexit, hbank]
      exact h1.2
    · rw [packedLine_eq, hentry, hexit, hbank]
      exact h2.2
  have hm : m.incident a c := ⟨hmvalid, hcomp, hwalls⟩
  -- the calibration
  have hne0 : ∀ (s : Side), ∀ x ∈ s.ray, x ≠ 0 := fun s x hx h => by
    have h' : 0 < s.sign * x := hx
    rw [h, mul_zero] at h'
    exact lt_irrefl _ h'
  have hmturn : ∀ (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y),
      m.turn x y = w.T ⟨(rayPt x hx, rayPt y hy), rayPt_ne hx hy h⟩ := fun x y hx hy h =>
    dite_eq_left ⟨real_mem_dm hx, real_mem_dm hy, fun e => h (Complex.ofReal_injective e)⟩
  have hag : ∀ (s : Side) (b : Passage), b.line → b.arg = logSecants b.I b.pos →
      ∀ σ τ, N29_8.Wall w.f s (packedPath b.pos) σ τ → ∀ x0 y0 : ℝ, x0 ∈ s.ray → y0 ∈ s.ray →
      x0 < y0 → ∀ s1 s2 : ℝ, b.pos s1 = m.liftMap x0 → b.pos s2 = m.liftMap y0 →
      secantAt b.pos (min s1 s2) (max s1 s2) = m.turn x0 y0 + s.select π 0 → m.agrees b s := by
    intro s b hb hbarg σ τ hwall x0 y0 hx0 hy0 h0 s1 s2 h1 h2 hsec
    have hpb := properLine_of_line hb
    have hlift : ∀ x ∈ s.ray, ∀ hx : x ≠ 0, m.liftMap (x : ℂ) = w.L (rayPt x hx) :=
      fun x _ hx => hmlift (rayPt x hx)
    refine agrees_of_pair hmvalid hb hbarg s ?_ ?_ ?_ hx0 hy0 h0 ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : s.ray.domRestrict (fun x : ℝ => m.liftMap x) =
          fun x => w.L (rayPt x.1 (hne0 s x.1 x.2)) := funext fun x => hlift _ x.2 _
      rw [e]
      exact w.L.continuous.comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _)
    · intro x hx x' hx' h
      have h' : m.liftMap (x : ℂ) = m.liftMap (x' : ℂ) := h
      rw [hlift x hx (hne0 s x hx), hlift x' hx' (hne0 s x' hx')] at h'
      exact Complex.ofReal_injective (congrArg Subtype.val (hLinj _ _ h'))
    · intro x hx
      have hE := (line_facts hpb).1
      have h := closure_arc hE hwall.1 hwall.2.2.1 (wall_dense hE hwall hx)
      obtain ⟨t', -, ht'⟩ := h
      have e : w.f (wallPt x) = packed (w.L (rayPt x (hne0 s x hx))) :=
        hw.val (rayPt x (hne0 s x hx))
      rw [hlift x hx (hne0 s x hx)]
      exact not_packed_line (ht'.trans e)
    · intro s0 t0 h3 h4
      have e1 : s0 = s1 := hb.2.2.1 (h3.trans h1.symm)
      have e2 : t0 = s2 := hb.2.2.1 (h4.trans h2.symm)
      have hne : s1 ≠ s2 := fun h => by
        have h' : m.liftMap (x0 : ℂ) = m.liftMap (y0 : ℂ) := by rw [← h1, ← h2, h]
        rw [hlift x0 hx0 (hne0 s x0 hx0), hlift y0 hy0 (hne0 s y0 hy0)] at h'
        exact h0.ne (Complex.ofReal_injective (congrArg Subtype.val (hLinj _ _ h')))
      have hspec := N29_1.logSecants_spec hpb
      have hbA : b.arg = logSecants univ b.pos := by rw [hbarg, hb.1]
      rw [← hbA] at hspec
      rw [e1, e2, ← secantAt_eq hspec.1 (fun t _ => hspec.2 t) (min_lt_max.2 hne)]
      exact hsec
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have h21 : (-2 : ℝ) ≠ -1 := by norm_num
  have hcala : m.agrees a .right := by
    refine hag .right a ha haarg _ _ hR 1 2 (by simp [Side.ray, Side.sign])
      (by simp [Side.ray, Side.sign]) one_lt_two t.1.1 t.1.2 ?_ ?_ ?_
    · rw [← congrFun hva, hw.r1]
      exact (hmlift pr.1.1).symm
    · rw [← congrFun hva, hw.r2]
      exact (hmlift pr.1.2).symm
    · rw [← hva, hw.rs, show Side.right.select π (0 : ℝ) = 0 from rfl, add_zero,
        hmturn 1 2 one_ne_zero two_ne_zero h12]
      rfl
  have hcalc : m.agrees c .left := by
    refine hag .left c hc hcarg _ _ hL (-2) (-1) (by simp [Side.ray, Side.sign])
      (by simp [Side.ray, Side.sign]) (by norm_num) t.2.1 t.2.2 ?_ ?_ ?_
    · rw [← congrFun hvc, hw.l1]
      exact (hmlift pl.1.1).symm
    · rw [← congrFun hvc, hw.l2]
      exact (hmlift pl.1.2).symm
    · rw [← hvc, hw.ls, show Side.left.select π (0 : ℝ) = π from rfl,
        hmturn (-2) (-1) (neg_ne_zero.2 two_ne_zero) (neg_ne_zero.2 one_ne_zero) h21]
      rfl
  -- the name and the point
  have hmproj : m.project w.mark = planeList i := by
    show Complex.exp (m.liftMap w.mark) = planeList i
    rw [hmliftH _ w.mark.2, hLH]
    exact hw.mark_val
  have hmphys : planeList i ∈ m.physical :=
    ⟨z1, hz1, by rw [hz1w]; exact hw.mark_val⟩
  have hmne : {j | planeList j ∈ m.physical}.Nonempty := ⟨i, hmphys⟩
  have hmi : sInf {j | planeList j ∈ m.physical} = i := by
    refine le_antisymm (Nat.sInf_le hmphys) (le_csInf hmne fun j hj => ?_)
    by_contra hlt
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hj
    exact hw.first j (not_le.1 hlt) ⟨z, hz⟩ (by rw [← hLH]; exact e)
  have hmsc : m.scaled := by
    unfold Lens.scaled
    dsimp only
    rw [hmi]
    exact ⟨w.mark, w.mark.2, hw.mark_norm, hmproj⟩
  have hmv : v ∈ m.physical :=
    ⟨L zv, mem_image_of_mem _ zv.2, by rw [hLH]; exact hw.point⟩
  refine ⟨m, hm, ⟨hcala, hcalc⟩, hmsc, hmv, ?_⟩
  -- the code of the lens
  have hinside : ∀ b : ℕ × ℕ, qball b ⊆ V ↔ Inside b w := by
    intro b
    have hbne : (qball b).Nonempty := ⟨_, Metric.mem_ball_self (by positivity)⟩
    have hbo : IsOpen (qball b) := Metric.isOpen_ball
    have hrayc : Continuous fun x : {x : ℝ // x ≠ 0} => w.L (rayPt x.1 x.2) :=
      w.L.continuous.comp
        ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _)
    have hHpre : IsOpen ((fun z : H => w.L (inD z)) ⁻¹' qball b) :=
      hbo.preimage (w.L.continuous.comp continuous_inD)
    constructor
    · intro hsub
      refine ⟨?_, fun x hx h => ?_⟩
      · have : Nonempty H := ⟨w.mark⟩
        obtain ⟨p, hp⟩ := hbne
        obtain ⟨z, hz, ez⟩ := hsub hp
        have hne : ((fun z : H => w.L (inD z)) ⁻¹' qball b).Nonempty :=
          ⟨⟨z, hz⟩, by
            change w.L (inD ⟨z, hz⟩) ∈ qball b
            rw [← hLH, ez]
            exact hp⟩
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_mem_open hHpre hne
        exact ⟨n, hn⟩
      · obtain ⟨z, hz, ez⟩ := hsub h
        rw [hLH ⟨z, hz⟩] at ez
        have e := congrArg Subtype.val (hLinj _ _ ez)
        have e' : z = ((x : ℝ) : ℂ) := e
        have : (0 : ℝ) < z.im := hz
        rw [e', Complex.ofReal_im] at this
        exact lt_irrefl _ this
    · rintro ⟨⟨n, hn⟩, hreal⟩
      have hbc : IsPreconnected (qball b) := (convex_ball _ _).isPreconnected
      refine hbc.subset_of_closure_inter_subset hVo
        ⟨_, hn, ⟨hpt n, (hpt n).2, hLH (hpt n)⟩⟩ ?_
      rintro z ⟨hzcl, hzb⟩
      obtain ⟨x, hx, hxz⟩ := hmemg z hzcl
      let R : Set ℂ := range fun x : {x : ℝ // x ≠ 0} => w.L (rayPt x.1 x.2)
      have hzR : z ∈ closure R → False := by
        intro hzR
        obtain ⟨p, hpb, x', rfl⟩ := mem_closure_iff.1 hzR _ hbo hzb
        have hopen : IsOpen {x : {x : ℝ // x ≠ 0} | w.L (rayPt x.1 x.2) ∈ qball b} :=
          hbo.preimage hrayc
        have hopen' := (isOpen_ne.isOpenEmbedding_subtypeVal
          (s := {x : ℝ | x ≠ 0})).isOpenMap _ hopen
        obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen' ⟨x'.1, x', hpb, rfl⟩
        obtain ⟨y', hy1, hy2⟩ := hq
        have hq0 : (q : ℝ) ≠ 0 := hy2 ▸ y'.2
        refine hreal q hq0 ?_
        have e : y' = ⟨(q : ℝ), hq0⟩ := Subtype.ext hy2
        rw [e] at hy1
        exact hy1
      by_cases hxH : x ∈ half
      · obtain ⟨q, hq, rfl⟩ := hxH
        rw [hgH q hq] at hxz
        have e := congrArg unpack hxz
        rw [unpack_packed, unpack_packed] at e
        exact ⟨q, hq, e⟩
      refine (hzR ?_).elim
      let S : Set Sph := range fun x : {x : ℝ // x ≠ 0} => pt ((x.1 : ℝ) : ℂ)
      have hSsub : S ⊆ closure half := by
        rintro _ ⟨x', rfl⟩
        exact (bd (rayPt x'.1 x'.2)).2
      have hxS : x ∈ closure S := by
        rw [N29_5.closure_half] at hx
        have hlim : ∀ (t : ℕ → ℝ), (∀ n, t n ≠ 0) → ∀ p : Sph,
            Tendsto (fun n => pt ((t n : ℝ) : ℂ)) atTop (𝓝 p) → p ∈ closure S :=
          fun t ht p h => mem_closure_of_tendsto h
            (Eventually.of_forall fun n => ⟨⟨t n, ht n⟩, rfl⟩)
        rcases hx with rfl | ⟨q, hq, rfl⟩
        · refine hlim (fun n => (n : ℝ) + 1) (fun n => by positivity) pole ?_
          have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ)) atTop (cocompact ℂ) := by
            rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
            have e : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
              funext n
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            rw [e]
            exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          have h2 : Tendsto (fun z : ℂ => (z : OnePoint ℂ)) (cocompact ℂ)
              (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
            rw [← coclosedCompact_eq_cocompact]
            exact OnePoint.tendsto_coe_infty
          exact h2.comp h1
        · have hq0 : q = 0 := by
            rcases lt_or_eq_of_le (show 0 ≤ q.im from hq) with him | him
            · exact absurd (mem_image_of_mem pt (show q ∈ H from him)) hxH
            have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [← him])
            rcases eq_or_ne q.re 0 with hre | hre
            · rw [← hqr, hre, Complex.ofReal_zero]
            refine (hzR ?_).elim
            have e : g (pt q) = packed (w.L (rayPt q.re hre)) := by
              have h := hg (rayPt q.re hre)
              change g (pt (q.re : ℂ)) = _ at h
              rwa [hqr] at h
            rw [e] at hxz
            have e' := congrArg unpack hxz
            rw [unpack_packed, unpack_packed] at e'
            exact subset_closure ⟨⟨q.re, hre⟩, e'⟩
          rw [hq0]
          refine hlim (fun n => 1 / ((n : ℝ) + 1)) (fun n => by positivity) (pt 0) ?_
          have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have h := (Complex.continuous_ofReal.tendsto 0).comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            simpa only [Complex.ofReal_zero, Function.comp_def] using h
          exact (OnePoint.continuous_coe.tendsto 0).comp h1
      have himg : packed z ∈ closure (packed '' R) := by
        have h1 : g x ∈ closure (g '' S) :=
          (hgc.mono (closure_minimal hSsub isClosed_closure)).image_closure
            (mem_image_of_mem _ hxS)
        have e : g '' S = packed '' R := by
          change g '' range (fun x : {x : ℝ // x ≠ 0} => pt ((x.1 : ℝ) : ℂ)) =
            packed '' range (fun x : {x : ℝ // x ≠ 0} => w.L (rayPt x.1 x.2))
          rw [← range_comp, ← range_comp]
          exact congrArg range (funext fun x' => hg (rayPt x'.1 x'.2))
        rwa [e, hxz] at h1
      have hemb : Topology.IsInducing packed := by
        have e : packed = fun z => pt (dia z) := funext packed_eq
        rw [e]
        refine OnePoint.isOpenEmbedding_coe.isInducing.comp ?_
        have hcont : ContinuousOn diaInv (range dia) :=
          continuousOn_diaInv.mono (range_subset_iff.2 dia_mem)
        have hcod : Topology.IsEmbedding (Set.codRestrict dia (range dia) mem_range_self) :=
          Function.LeftInverse.isEmbedding (f := fun y : range dia => diaInv y.1)
            (fun z => diaInv_dia z) (continuousOn_iff_continuous_domRestrict.1 hcont)
            (continuous_dia.codRestrict _)
        exact (Topology.IsEmbedding.subtypeVal.comp hcod).isInducing
      rw [hemb.closure_eq_preimage_closure_image]
      exact himg
  have hroom : room w = m.dom := by
    refine SetLike.coe_injective ?_
    change (⋃ b ∈ {b | Inside b w}, qball b) = V
    refine Subset.antisymm (iUnion₂_subset fun b hb => (hinside b).2 hb) fun z hz => ?_
    obtain ⟨b, hzb, hbV⟩ := exists_cqball hVo hz
    exact mem_iUnion₂.2 ⟨b, (hinside b).1 (subset_closure.trans hbV), hzb⟩
  have harg0 : arg0 w = m.liftMap := by
    funext z
    unfold arg0
    split_ifs with h
    · exact (hmlift ⟨z, h⟩).symm
    · rfl
  have hT12 : w.T pr = m.turn 1 2 := by
    have h := hmturn 1 2 one_ne_zero two_ne_zero h12
    rw [Complex.ofReal_one, Complex.ofReal_ofNat] at h
    exact h.symm
  have hI : Complex.I ∈ H := by
    show 0 < Complex.I.im
    simp
  unfold readCode
  rw [ite_eq_left hr, hwd, hroom, harg0, hT12, argRead_eq hmvalid hI]
  rfl

/-! ### The selection -/

/-- On good walls the chart code of the marked lens is, almost everywhere, a measurable function of
the walls, the case of no lens included. -/
theorem markedSelect {X : Type} [MeasurableSpace X] (k : ℝ) (hk : 0 < k) (hu : k < 4) (e : Side)
    (v : ℂ) (μ : Measure X) [IsFiniteMeasure μ] (d : X → Walls) (hd : AEMeasurable d μ)
    (hs : ∀ᵐ x ∂μ, SampleRay (d x).1 ∧ SampleRay (d x).2)
    (hn : ∀ᵐ x ∂μ, WallLines k (d x) e ∧
      InjOn Complex.exp ((incidentPair k (d x) e).1.gapRegion (incidentPair k (d x) e).2)) :
    ∃ β : Walls → Window × SphereMap × ℝ, Measurable β ∧
      ∀ᵐ x ∂μ, (diskAt k (d x) e v).chartCode = β (d x) := by
  obtain ⟨Y, hY, hYe⟩ := exists_code k e
  have : Nonempty BankMap := ⟨ContinuousMap.const _ pole⟩
  have : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  obtain ⟨F, hF, hFm⟩ := SupercriticalConformalCovariance.Selection.analytic_uniformization
    (X := Code) (Y := ℕ × Raw2) (measurableSet_sel v).analyticSet
  have hG : AEMeasurable (F ∘ Y) (μ.map d) :=
    SupercriticalConformalCovariance.Selection.umap_comp_aemeasurable hFm hY _
  have hβ : AEMeasurable (fun w => readCode v (Y w, F (Y w))) (μ.map d) :=
    (measurable_readCode v).comp_aemeasurable (hY.aemeasurable.prodMk hG)
  refine ⟨hβ.mk _, hβ.measurable_mk, ?_⟩
  filter_upwards [hs, hn, ae_of_ae_map hd hβ.ae_eq_mk] with x hsx hnx hx
  rw [← hx]
  have hw := hnx.1
  have hinj := hnx.2
  have ha : (incidentPair k (d x) e).1.line := hw.1
  have hc : (incidentPair k (d x) e).2.line := hw.2.1
  have harg := walls_arg k (d x) e
  have hy := fun q => (hYe (d x) hsx.1 hsx.2 q).1
  have hy' := fun q => (hYe (d x) hsx.1 hsx.2 q).2
  have hlens : ∀ r : ℕ × Raw2, (Y (d x), r) ∈ Sel v →
      ∃ m : Lens, (m.atWalls k (d x) e ∧ m.scaled ∧ v ∈ m.physical) ∧
        m.chartCode = readCode v (Y (d x), r) := by
    intro r hr
    obtain ⟨m, h1, h2, h3, h4, h5⟩ := cand_lens ha hc harg.1 harg.2 hr hy hy'
    exact ⟨m, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  by_cases hex : ∃ l : Lens, l.atWalls k (d x) e ∧ l.scaled ∧ v ∈ l.physical
  · have hspec : (diskAt k (d x) e v).atWalls k (d x) e ∧ (diskAt k (d x) e v).scaled ∧
        v ∈ (diskAt k (d x) e v).physical := Classical.epsilon_spec hex
    obtain ⟨l, hl1, hl2, hl3⟩ := hex
    obtain ⟨i, r, hr⟩ := lens_cand ha hc harg.1 harg.2 hl1.1 hl1.2 hl2 hl3 hy hy'
    have hmem := hF (Y (d x)) ⟨(Y (d x), (i, r)), hr, rfl⟩
    obtain ⟨m, hm, hcode⟩ := hlens _ hmem
    rw [← hcode]
    exact markedUnique k hk hu (d x) e v hw hinj _ m hspec.1 hspec.2.1 hspec.2.2 hm.1 hm.2.1
      hm.2.2
  · have hnot : (Y (d x), F (Y (d x))) ∉ Sel v := fun h => by
      obtain ⟨m, hm, -⟩ := hlens _ h
      exact hex ⟨m, hm⟩
    have e' : (fun l : Lens => l.atWalls k (d x) e ∧ l.scaled ∧ v ∈ l.physical) =
        fun _ => False :=
      funext fun l => propext ⟨fun h => hex ⟨l, h⟩, False.elim⟩
    unfold readCode
    rw [ite_eq_right hnot]
    unfold diskAt
    rw [e']

end IGBlueprint.Lib.N34_4
