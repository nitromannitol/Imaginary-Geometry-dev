import IGBlueprint.Lib.N29_8PropShift
import IGBlueprint.Lib.N29_8Lens

/-!
# Node 29.8, proper domains: stopped walls and stopped traversals on another sheet

* `walls_shL`: the walls of a bounded lens drawn by two stopped lines, for the lens and the lines
  translated together;
* `par_between`, `par_between_map`: a piece of a simple curve, and its image, on another clock.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Lens

local notation "𝕀" => unitInterval

theorem packedTo_congr {a b : Passage} {T : ℝ} (h : ∀ t ≤ T, a.pos t = b.pos t) :
    a.packedTo T = b.packedTo T := by
  refine N5_2.ofFun_congr fun u hu => ?_
  show (if u ≤ 0 then _ else _) = if u ≤ 0 then _ else _
  by_cases h0 : u ≤ 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0,
      h _ (by linarith [Real.log_nonpos (not_le.1 h0).le hu.2])]

theorem properLine_add {f : ℝ → ℂ} (h : ProperLine f) (c : ℂ) : ProperLine fun t => f t + c :=
  ⟨h.cont.add continuous_const, fun _ _ he => h.inj (add_right_cancel he),
    (tendsto_atBot_add_const_right _ c.re h.lo).congr fun _ => (Complex.add_re _ _).symm,
    (tendsto_atTop_add_const_right _ c.re h.hi).congr fun _ => (Complex.add_re _ _).symm⟩

section Par
variable {X : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X r φ)
include h

theorem par_mem {s : ℝ} (hs : s ∈ 𝕀) : r s ∈ X.trace := ⟨φ s, h.mem s hs, h.run s hs⟩

theorem par_precedes {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (hst : s ≤ t) : X.precedes (r s) (r t) :=
  ⟨par_mem h hs, par_mem h ht, by
    rw [par_first h hs, par_first h ht]; exact h.mono.monotoneOn hs ht hst⟩

theorem par_trace {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (hst : s < t) :
    (X.between (r s) (r t)).trace = r '' Icc s t := by
  unfold Curve.between
  rw [par_first h hs, par_first h ht, N15_1.trace_part _ (h.mem s hs).1 (h.mono hs ht hst).le
    (h.mem t ht).2, h.image hs ht]

theorem par_whole : X.trace = r '' Icc 0 1 := by
  have := h.image (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [h.zero, h.one] at this
  exact this

theorem par_cont : ContinuousOn φ 𝕀 := by
  let F : 𝕀 → 𝕀 := fun u => ⟨φ u, h.mem u u.2⟩
  have hF : Continuous F := Monotone.continuous_of_surjective
    (fun u v huv => h.mono.monotoneOn u.2 v.2 huv) fun u => by
      obtain ⟨t, ht, he⟩ := h.surj u u.2
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hF)

theorem par_congr {q : ℝ → Sph} (hq : ∀ t ∈ 𝕀, r t = q t) : Par X q φ :=
  ⟨h.simple, h.mem, fun t ht => (h.run t ht).trans (hq t ht), h.mono, h.surj⟩

/-- Another clock. -/
theorem par_comp {m : ℝ → ℝ} (h1 : ∀ t ∈ 𝕀, m t ∈ 𝕀) (h2 : StrictMonoOn m 𝕀)
    (h3 : ∀ u ∈ 𝕀, ∃ t ∈ 𝕀, m t = u) : Par X (r ∘ m) (φ ∘ m) :=
  ⟨h.simple, fun t ht => h.mem _ (h1 t ht), fun t ht => h.run _ (h1 t ht),
    fun _ hs _ ht hst => h.mono (h1 _ hs) (h1 _ ht) (h2 hs ht hst), fun u hu => by
      obtain ⟨v, hv, rfl⟩ := h.surj u hu
      obtain ⟨t, ht, rfl⟩ := h3 v hv
      exact ⟨t, ht, rfl⟩⟩

theorem par_map {g : Sph → Sph} (hg : ContinuousOn g X.trace) : X.map g = Curve.ofFun (g ∘ r) := by
  have e : ∀ u ∈ 𝕀, (g ∘ r) u = ((g ∘ X.run) ∘ φ) u := fun u hu =>
    congrArg g (h.run u hu).symm
  rw [N5_2.ofFun_congr e]
  refine (N5_2.ofFun_comp ?_ h.mem (par_cont h) h.mono.monotoneOn h.zero h.one).symm
  exact hg.comp (continuousOn_run X) fun u hu => ⟨u, hu, rfl⟩
where
  continuousOn_run (X : Curve) : ContinuousOn X.run 𝕀 := by
    have : ContinuousOn (fun t => X.rep (projIcc 0 1 zero_le_one t)) 𝕀 :=
      (X.rep.continuous.comp continuous_projIcc).continuousOn
    refine this.congr fun t ht => ?_
    show X.run t = X.rep (projIcc 0 1 zero_le_one t)
    unfold Curve.run
    rw [dite_eq_left ht, projIcc_of_mem _ ht]

/-- A piece of a simple curve on the clock of the whole curve. -/
theorem par_between {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (hst : s < t) :
    ∃ ψ, Par (X.between (r s) (r t)) (fun u => r (s + (t - s) * u)) ψ := by
  have hφ := h.mono hs ht hst
  have hφ' := sub_pos.2 hφ
  have hst' := sub_pos.2 hst
  have hsI : ∀ u ∈ 𝕀, s + (t - s) * u ∈ Icc s t := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hI : Icc s t ⊆ 𝕀 := Icc_subset_Icc hs.1 ht.2
  have hpI : ∀ u ∈ 𝕀, φ s + (φ t - φ s) * u ∈ 𝕀 := fun u hu =>
    ⟨by nlinarith [hu.1, (h.mem s hs).1], by nlinarith [hu.2, (h.mem t ht).2]⟩
  have hc : Continuous fun u : 𝕀 => X.run (φ s + (φ t - φ s) * u) :=
    (par_map.continuousOn_run X).comp_continuous (by fun_prop) fun u => hpI u u.2
  have hi : Function.Injective (⟨_, hc⟩ : RawCurve) := fun u v he => by
    have h1 := h.simple (hpI u u.2) (hpI v v.2) he
    exact Subtype.ext (mul_left_cancel₀ hφ'.ne' (add_left_cancel h1))
  have e : X.between (r s) (r t) = Curve.ofRaw ⟨_, hc⟩ := by
    unfold Curve.between
    rw [par_first h hs, par_first h ht]
    exact N1_2.ofFun_eq_ofRaw fun u => rfl
  obtain ⟨ψ, hψ⟩ := par_ofRaw hi
  rw [← e] at hψ
  let m : ℝ → ℝ := fun u => (φ (s + (t - s) * u) - φ s) / (φ t - φ s)
  have hmv : ∀ u, φ s + (φ t - φ s) * m u = φ (s + (t - s) * u) := fun u => by
    show φ s + (φ t - φ s) * (_ / _) = _
    rw [mul_div_cancel₀ _ hφ'.ne']; ring
  have hm1 : ∀ u ∈ 𝕀, m u ∈ 𝕀 := fun u hu => by
    have h1 := hsI u hu
    have h2 := h.mono.monotoneOn hs (hI h1) h1.1
    have h3 := h.mono.monotoneOn (hI h1) ht h1.2
    exact ⟨div_nonneg (by linarith) hφ'.le, (div_le_one hφ').2 (by linarith)⟩
  refine ⟨_, par_congr (par_comp hψ hm1 (fun u hu v hv huv => ?_) fun u hu => ?_) fun u hu => ?_⟩
  · refine div_lt_div_of_pos_right (sub_lt_sub_right (h.mono (hI (hsI u hu)) (hI (hsI v hv)) ?_) _) hφ'
    nlinarith
  · obtain ⟨v, hv, he⟩ := h.surj _ (hpI u hu)
    have h1 : s ≤ v := (h.mono.le_iff_le hs hv).1 (by rw [he]; nlinarith [hu.1])
    have h2 : v ≤ t := (h.mono.le_iff_le hv ht).1 (by rw [he]; nlinarith [hu.2])
    refine ⟨(v - s) / (t - s), ⟨div_nonneg (by linarith) hst'.le, (div_le_one hst').2 (by linarith)⟩, ?_⟩
    show (φ (s + (t - s) * ((v - s) / (t - s))) - φ s) / _ = u
    rw [mul_div_cancel₀ _ hst'.ne', add_sub_cancel, he, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hφ'.ne']
  · show X.run (φ s + (φ t - φ s) * ((projIcc 0 1 zero_le_one (m u) : 𝕀) : ℝ)) = _
    rw [projIcc_of_mem _ (hm1 u hu)]
    show X.run (φ s + (φ t - φ s) * m u) = _
    rw [hmv, h.run _ (hI (hsI u hu))]

/-- The image of a piece of a simple curve. -/
theorem par_between_map {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (hst : s < t) {g : Sph → Sph}
    (hg : ContinuousOn g (r '' Icc s t)) :
    (X.between (r s) (r t)).map g = Curve.ofFun fun u => g (r (s + (t - s) * u)) := by
  obtain ⟨ψ, hψ⟩ := par_between h hs ht hst
  exact par_map hψ (by rw [par_trace h hs ht hst]; exact hg)

end Par

/-! ### The walls of the translated lens -/

theorem par_shp {a a' : Passage} {c : ℂ} {T : ℝ} (ha' : ∀ t ≤ T, a'.pos t = a.pos t - c)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    pt (lineArc a'.pos (clk T u)) = shp c (pt (lineArc a.pos (clk T u))) := by
  have h1 : clk T u ∈ Ioo (0 : ℝ) 1 := ⟨clk_pos hu.1, (clk_mem hu.1.le).2⟩
  have h2 : lt (clk T u) ≤ T := by rw [lt_clk hu.1]; linarith [Real.log_nonpos hu.1.le hu.2]
  rw [lineArc_mid h1, lineArc_mid h1, shp_pk, ha' _ h2]

theorem wall_shL {l : Lens} (hv : l.valid) (hK : IsCompact (closure (points l.dom))) {a a' : Passage}
    {c : ℂ} {T : ℝ} (ha : ProperLine a.pos) (haa : ProperLine a'.pos)
    (ha' : ∀ t ≤ T, a'.pos t = a.pos t - c) {s : Side}
    (hp : (a.packedTo T).precedes l.entry l.exit)
    (hb : ((a.packedTo T).between l.entry l.exit).openTrace = bank l.chart s) :
    (a'.packedTo T).precedes (shL l c).entry (shL l c).exit ∧
      ((a'.packedTo T).between (shL l c).entry (shL l c).exit).openTrace =
        bank (shL l c).chart s := by
  obtain ⟨φ, h⟩ := stopped_par ha T
  obtain ⟨φ', h'⟩ := stopped_par haa T
  have hee := entry_ne_exit hv
  have hen := (chart_eq hv hK (N4_5.pt_mem_closure_half (z := 0) (by simp))).2
  obtain ⟨u, hu, he⟩ := par_point h hp.1
  obtain ⟨w, hw, hx⟩ := par_point h hp.2.1
  have huw : u < w := by
    have h1 := hp.2.2
    rw [he, hx, par_first h hu, par_first h hw, h.mono.le_iff_le hu hw] at h1
    exact lt_of_le_of_ne h1 fun h2 => hee (by rw [he, hx, h2])
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 fun h0 => neg_one_notMem_Diam ?_
    have h1 : l.entry = pt (-1) := by rw [he, ← h0, clk_zero, lineArc_zero]
    have h2 : (-1 : ℂ) = pk (unpack l.entry) := OnePoint.coe_injective (h1.symm.trans hen)
    rw [h2]; exact pk_mem _
  have e1 : (shL l c).entry = pt (lineArc a'.pos (clk T u)) := by
    rw [par_shp ha' ⟨hu0, hu.2⟩, ← he]; rfl
  have e2 : (shL l c).exit = pt (lineArc a'.pos (clk T w)) := by
    rw [par_shp ha' ⟨hu0.trans huw, hw.2⟩, ← hx]; rfl
  rw [e1, e2]
  refine ⟨par_precedes h' hu hw huw.le, ?_⟩
  rw [par_open h' hu hw huw]
  rw [he, hx, par_open h hu hw huw] at hb
  unfold bank at hb ⊢
  rw [show (shL l c).chart = shp c ∘ l.chart from rfl, image_comp, ← hb, image_image]
  exact image_congr fun x hx => par_shp ha' ⟨hu0.trans hx.1, hx.2.le.trans hw.2⟩

theorem walls_shL {l : Lens} (hv : l.valid) (hK : IsCompact (closure (points l.dom)))
    {a a' d d' : Passage} {c : ℂ} {T : ℝ} (ha : ProperLine a.pos) (haa : ProperLine a'.pos)
    (ha' : ∀ t ≤ T, a'.pos t = a.pos t - c) (hd : ProperLine d.pos) (hdd : ProperLine d'.pos)
    (hd' : ∀ t ≤ T, d'.pos t = d.pos t - c) (hw : l.walls (a.packedTo T) (d.packedTo T)) :
    (shL l c).walls (a'.packedTo T) (d'.packedTo T) := by
  obtain ⟨h1, h2⟩ := wall_shL hv hK ha haa ha' hw.1 hw.2.2.1
  obtain ⟨h3, h4⟩ := wall_shL hv hK hd hdd hd' hw.2.1 hw.2.2.2
  exact ⟨h1, h3, h2, h4⟩

end IGBlueprint.Lib.N29_8Prop
