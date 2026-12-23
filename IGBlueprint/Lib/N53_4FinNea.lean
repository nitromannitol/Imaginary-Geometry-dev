import IGBlueprint.Lib.N53_4FinLcl
import IGBlueprint.Lib.N53_4FinGlu
import IGBlueprint.Lib.N48_6FinKer

/-!
# Node 53.4: step 2: the hypotheses of 45.1

`near`: at a time in a cell the future of the projected path is near a path off its past. `run_valid`: the projected path is a valid lift.
`shift_valid`: validity does not depend on the clock. `nearStep`: step 2 of the node.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N53_2Fin (deck_zero' Ex)
open IGBlueprint.Lib.N48_4Fin

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens}

/-- The projection of a path in the logarithmic plane. -/
def prj (S : ℝ → ℂ) : InwardLift := ⟨fun t => Complex.exp (S t), S⟩

theorem mem_ex {s : ℝ} {z : ℂ} : Complex.exp z ∈ (prj S).X '' Iic s ↔ z ∈ Ex (S '' Iic s) := by
  constructor
  · rintro ⟨t, ht, e⟩
    obtain ⟨n, hn⟩ := N29_5Fin.exp_eq_deck (show Complex.exp (S t) = Complex.exp z from e)
    exact ⟨n, t, ht, hn⟩
  · rintro ⟨n, t, ht, e⟩
    exact ⟨t, ht, by show Complex.exp (S t) = _; rw [e, N29_5Fin.exp_deck]⟩

namespace Run'

variable (H : Run a c T B φ S)
include H

theorem cX : Continuous (prj S).X := Complex.continuous_exp.comp H.cS

theorem norm_top : Tendsto (fun t => ‖(prj S).X t‖) atBot atTop := by
  have : (fun t => ‖(prj S).X t‖) = Real.exp ∘ (Complex.re ∘ S) := funext fun t => Complex.norm_exp _
  rw [this]; exact Real.tendsto_exp_atTop.comp H.top

theorem to_zero : Tendsto (prj S).X atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : (fun t => ‖(prj S).X t‖) = Real.exp ∘ (Complex.re ∘ S) := funext fun t => Complex.norm_exp _
  rw [this]; exact Real.tendsto_exp_atBot.comp H.bot

theorem closed_past (s : ℝ) : IsClosed ((prj S).X '' Iic s) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨M, hM⟩ := (tendsto_atBot_atTop.1 (norm_top H)) (‖z‖ + 1)
  have h1 : (prj S).X '' Iic s ⊆ (prj S).X '' Icc M s ∪ {w | ‖z‖ + 1 ≤ ‖w‖} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total M t with h | h
    · exact .inl ⟨t, ⟨h, ht⟩, rfl⟩
    · exact .inr (hM t h)
  rcases closure_minimal h1 ((isCompact_Icc.image (cX H)).isClosed.union (isClosed_le continuous_const continuous_norm)) hz with ⟨t, ht, e⟩ | h
  · exact ⟨t, ht.2, e⟩
  · have h : ‖z‖ + 1 ≤ ‖z‖ := h
    linarith

omit H in
theorem zero_off (s : ℝ) : (0 : ℂ) ∈ ((prj S).X '' Iic s)ᶜ := by rintro ⟨t, -, e⟩; exact Complex.exp_ne_zero _ e

theorem dom_open (s : ℝ) : IsOpen ((prj S).dom s) := (closed_past H s).isOpen_compl.connectedComponentIn

omit H in
theorem dom_zero (s : ℝ) : (0 : ℂ) ∈ (prj S).dom s := mem_connectedComponentIn (zero_off s)

/-- **At a time in a cell the future is near a path in the domain**, in the logarithmic plane. -/
theorem near (hO : ∀ l ∈ T, Own (B l)) (hl : l ∈ T) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : φ l v₀ < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc (φ l v₀) u) ∧ (∀ r ∈ Icc (φ l v₀) u, Complex.exp (v r) ∈ (prj S).dom (φ l v₀)) ∧
      ∀ r ∈ Icc (φ l v₀) u, dist (v r) (S r) < ε := by
  set s := φ l v₀ with hs
  -- a late time near the end
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (dom_open H s) 0 (dom_zero s)
  obtain ⟨u', hu', h2⟩ := ((eventually_ge_atTop u).and (H.bot.eventually_le_atBot (Real.log (δ/2) - 1))).exists
  obtain ⟨v, c1, c2, c3⟩ := glue (D := {t | S t ∈ upSet a.pos ∩ downSet c.pos ∧ S t ∉ Ex (S '' Iic s)}) (Ω := (Ex (S '' Iic s))ᶜ) H.cS
    (by
      have : Ex (S '' Iic s) = Complex.exp ⁻¹' ((prj S).X '' Iic s) := by ext z; exact mem_ex.symm
      rw [this]; exact ((closed_past H s).preimage Complex.continuous_exp).isOpen_compl)
    (hu.trans_le hu') (fun a' b' ha hab => (grow H hO ha hab).imp fun t ht => ⟨ht.1, ht.2⟩) (fun τ hτ ε hε => view H hO hl hv₀ hτ hε)
    (lt_min hε one_pos)
  have h3 : IsPreconnected ((fun r => Complex.exp (v r)) '' Icc s u') := isPreconnected_Icc.image _ (Complex.continuous_exp.comp_continuousOn c1)
  have h4 : (fun r => Complex.exp (v r)) '' Icc s u' ⊆ ((prj S).X '' Iic s)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ h; exact c2 hr (mem_ex.1 h)
  have h5 : Complex.exp (v u') ∈ (prj S).dom s := by
    refine h1 ?_
    have hm : u' ∈ Icc s u' := ⟨(hu.le.trans hu'), le_rfl⟩
    have h6 := (c3 u' hm).trans_le (min_le_right _ _)
    have h7 := (Complex.abs_re_le_norm (v u' - S u')).trans_lt (by rwa [dist_eq_norm] at h6)
    rw [Complex.sub_re, abs_lt] at h7
    have h2 : (S u').re ≤ Real.log (δ/2) - 1 := h2
    rw [mem_ball_zero_iff, Complex.norm_exp]
    calc Real.exp (v u').re ≤ Real.exp (Real.log (δ/2)) := Real.exp_le_exp.2 (by linarith)
      _ = δ/2 := Real.exp_log (half_pos hδ)
      _ < δ := half_lt_self hδ
  have h8 : ∀ r ∈ Icc s u', Complex.exp (v r) ∈ (prj S).dom s := fun r hr => by
    have h9 := h3.subset_connectedComponentIn (mem_image_of_mem _ (⟨hu.le.trans hu', le_rfl⟩ : u' ∈ Icc s u')) h4
    have h10 := connectedComponentIn_eq h5
    have h11 := h9 (mem_image_of_mem _ hr)
    show _ ∈ connectedComponentIn _ _
    rw [h10]; exact h11
  have hsub : Icc s u ⊆ Icc s u' := Icc_subset_Icc_right hu'
  exact ⟨v, c1.mono hsub, fun r hr => h8 r (hsub hr), fun r hr => (c3 r (hsub hr)).trans_le (min_le_left _ _)⟩

/-- Off the past the path is in the domain. -/
theorem in_domain (hO : ∀ l ∈ T, Own (B l)) (hl : l ∈ T) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) {r : ℝ} (hr : φ l v₀ < r) (h : S r ∉ Ex (S '' Iic (φ l v₀))) :
    (prj S).X r ∈ (prj S).dom (φ l v₀) := by
  have h0 : IsOpen (Complex.exp ⁻¹' ((prj S).X '' Iic (φ l v₀))ᶜ) := (closed_past H _).isOpen_compl.preimage Complex.continuous_exp
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 h0 (S r) (fun h' => h (mem_ex.1 h'))
  obtain ⟨v, -, h2, h3⟩ := near H hO hl hv₀ hr hε
  have h4 := h2 r ⟨hr.le, le_rfl⟩
  have h5 := h3 r ⟨hr.le, le_rfl⟩
  have h6 : IsPreconnected (Complex.exp '' ball (S r) ε) := (convex_ball _ _).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have h7 := h6.subset_connectedComponentIn (mem_image_of_mem _ (mem_ball.2 h5)) (image_subset_iff.2 h1)
  show _ ∈ connectedComponentIn _ _
  rw [connectedComponentIn_eq h4]
  exact h7 (mem_image_of_mem _ (mem_ball_self hε))

omit H in
theorem dom_anti {s t : ℝ} (h : s ≤ t) : (prj S).dom t ⊆ (prj S).dom s :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h)))

/-- **The projected path is a valid lift.** -/
theorem run_valid (hO : ∀ l ∈ T, Own (B l)) : (prj S).valid := by
  refine ⟨cX H, ?_, to_zero H, H.cS, fun t => ⟨rfl, Complex.exp_ne_zero _⟩, fun s t hst => ?_, fun x => ?_⟩
  · exact OnePoint.tendsto_coe_infty.comp ((tendsto_norm_atTop_iff_cobounded.1 (norm_top H)).trans_eq (Metric.cobounded_eq_cocompact.trans coclosedCompact_eq_cocompact.symm)) |>.trans
      (by rw [show pole = (OnePoint.infty : Sph) from rfl])
  · obtain ⟨l, hl, _, ⟨h1, h2⟩, v, hv, rfl⟩ := H.dens s t hst
    obtain ⟨r, hr, -, h3⟩ := grow H hO (le_refl (φ l v)) h2
    refine ⟨dom_anti hst.le, fun h4 => ?_⟩
    have h5 := h4 (dom_anti h1.le (in_domain H hO hl hv hr.1 h3))
    exact connectedComponentIn_subset _ _ h5 ⟨r, hr.2.le, rfl⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, hl, _, ⟨h1, h2⟩, v, hv, rfl⟩ := H.dens x (x + ε) (by linarith)
    refine ⟨φ l v, fun u hu ε' hε' => ?_, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    -- the exponential map is uniformly continuous near the path
    have hK : IsCompact (cthickening 1 (S '' Icc (φ l v) u)) := (isCompact_Icc.image H.cS).cthickening
    obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous Complex.continuous_exp.continuousOn) ε' hε'
    obtain ⟨w, c1, c2, c3⟩ := near H hO hl hv hu (lt_min hδ one_pos)
    refine ⟨fun r => Complex.exp (w r), Complex.continuous_exp.comp_continuousOn c1, c2, fun r hr => ?_⟩
    have h4 := c3 r hr
    refine h3 _ ?_ _ ?_ (h4.trans_le (min_le_left _ _))
    · exact mem_cthickening_of_dist_le _ (S r) _ _ (mem_image_of_mem _ hr) (h4.le.trans (min_le_right _ _))
    · exact self_subset_cthickening _ (mem_image_of_mem _ hr)

end Run'

/-! ### The clock -/

theorem dom_shift {d e : InwardLift} (ψ : ℝ ≃o ℝ) (h : ∀ t, d.L (ψ t) = e.L t) (hd : ∀ t, d.X t = Complex.exp (d.L t)) (he : ∀ t, e.X t = Complex.exp (e.L t))
    (t : ℝ) : d.dom (ψ t) = e.dom t := by
  have : d.X '' Iic (ψ t) = e.X '' Iic t := by
    rw [← ψ.image_Iic, image_image]
    exact image_congr fun r _ => by rw [hd, he, h]
  unfold InwardLift.dom; rw [this]

/-- **Validity does not depend on the clock.** -/
theorem shift_valid {d e : InwardLift} (ψ : ℝ ≃o ℝ) (h : ∀ t, d.L (ψ t) = e.L t) (hd : ∀ t, d.X t = Complex.exp (d.L t)) (he : e.valid) : d.valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  have he' : ∀ t, e.X t = Complex.exp (e.L t) := fun t => (h5 t).1.symm
  have hX : ∀ t, d.X (ψ t) = e.X t := fun t => by rw [hd, he', h]
  have eX : d.X = e.X ∘ ψ.symm := funext fun t => by rw [Function.comp_apply, ← hX, ψ.apply_symm_apply]
  have eL : d.L = e.L ∘ ψ.symm := funext fun t => by rw [Function.comp_apply, ← h, ψ.apply_symm_apply]
  have hdom : ∀ t, d.dom t = e.dom (ψ.symm t) := fun t => by rw [← dom_shift ψ h hd he', ψ.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨(hd t).symm, by rw [hd]; exact Complex.exp_ne_zero _⟩, fun s t hst => ?_, ?_⟩
  · rw [eX]; exact h1.comp ψ.symm.continuous
  · rw [eX, ← Function.comp_assoc]; exact h2.comp ψ.symm.tendsto_atBot
  · rw [eX]; exact h3.comp ψ.symm.tendsto_atTop
  · rw [eL]; exact h4.comp ψ.symm.continuous
  · rw [hdom, hdom]; exact h6 _ _ (ψ.symm.strictMono hst)
  · refine (ψ.surjective.denseRange.dense_image ψ.continuous h7).mono ?_
    rintro _ ⟨t, ht, rfl⟩ u hu ε hε
    have hu' : t < ψ.symm u := by rwa [ψ.lt_symm_apply]
    obtain ⟨v, c1, c2, c3⟩ := ht _ hu' ε hε
    have hm : MapsTo ψ.symm (Icc (ψ t) u) (Icc t (ψ.symm u)) := fun r hr => ⟨(ψ.le_symm_apply).2 hr.1, ψ.symm.monotone hr.2⟩
    refine ⟨v ∘ ψ.symm, c1.comp ψ.symm.continuous.continuousOn hm, fun r hr => ?_, fun r hr => ?_⟩
    · rw [hdom, ψ.symm_apply_apply]; exact c2 (hm hr)
    · rw [eX]; exact c3 _ (hm hr)

/-- The clock of a parametrization on the real line. -/
theorem exists_clock {X : Curve} {F : ℝ → Sph} {χ : ℝ → ℝ} (hX : Ck X F χ) :
    ∃ ψ : ℝ ≃o ℝ, ∀ t, Real.sigmoid (ψ t) = χ (Real.sigmoid t) := by
  have h1 : ∀ x ∈ Ioo (0:ℝ) 1, χ x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨by rw [← hX.zero]; exact hX.mono i0 (Ioo_subset_Icc_self hx) hx.1, by rw [← hX.one]; exact hX.mono (Ioo_subset_Icc_self hx) i1 hx.2⟩
  have h2 : StrictMono fun t => N29_5Fin.lt (χ (Real.sigmoid t)) := fun s t h =>
    N29_5Fin.lt_strictMono (h1 _ (sig_mem s)) (h1 _ (sig_mem t)) (hX.mono (Ioo_subset_Icc_self (sig_mem s)) (Ioo_subset_Icc_self (sig_mem t)) (Real.sigmoid_lt h))
  have h3 : Function.Surjective fun t => N29_5Fin.lt (χ (Real.sigmoid t)) := fun y => by
    obtain ⟨x, hx, e⟩ := hX.surj (Ioo_subset_Icc_self (sig_mem y))
    have hx' : x ∈ Ioo (0:ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
      · rintro rfl; rw [hX.zero] at e; exact absurd e.symm (sig_mem y).1.ne'
      · rintro rfl; rw [hX.one] at e; exact absurd e.symm (sig_mem y).2.ne
    exact ⟨N29_5Fin.lt x, by show N29_5Fin.lt (χ (Real.sigmoid (N29_5Fin.lt x))) = y; rw [sig_lt hx', e, lt_sig]⟩
  exact ⟨h2.orderIsoOfSurjective _ h3, fun t => sig_lt (h1 _ (sig_mem t))⟩

theorem Run'.lin_strip (H : Run a c T B φ S) : (∃ ψ : ℝ ≃o ℝ, ∀ t, (lin (strip S)).L (ψ t) = S t) ∧ Ends (strip S) := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  obtain ⟨ψ, hψ⟩ := exists_clock hX
  have hs : ∀ t : ℝ, Real.exp t / (1 + Real.exp t) = Real.sigmoid t := fun t => by
    rw [Real.sigmoid_def, Real.exp_neg]; have := Real.exp_pos t; field_simp; ring
  have h1 : ∀ t, (strip S).run (Real.sigmoid (ψ t)) = packed (S t) := fun t => by
    rw [hψ, hX.run _ (Ioo_subset_Icc_self (sig_mem t))]; show pt (stp S _) = _; rw [stp_sig]; rfl
  refine ⟨⟨ψ, fun t => ?_⟩, ?_, ?_, fun t ht => ?_⟩
  · show unpack ((strip S).run _) = _
    rw [hs, h1]; exact N29_5Fin.unpack_pk _
  · show (strip S).run 0 = _
    have := hX.run 0 i0; rw [hX.zero] at this; rw [this, stp_zero]
  · show (strip S).run 1 = _
    have := hX.run 1 i1; rw [hX.one] at this; rw [this, stp_one]
  · refine ⟨S (ψ.symm (N29_5Fin.lt t)), ?_⟩
    rw [← h1, ψ.apply_symm_apply, sig_lt ht]

/-- The concatenation of one field. -/
structure Str' (K : ℝ) (p : Seed) (g : PlaneField) (T : Set Lens) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) : Prop where
  occ : ∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled
  run : Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (crd K p g) φ S
  own : ∀ l ∈ T, Own (crd K p g l)
  eq : lowStrip K p g = strip S
  clk : ∃ ψ : ℝ ≃o ℝ, ∀ t, (lin (lowStrip K p g)).L (ψ t) = S t

theorem Fld.str {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r} (hK : narrow K) (H : Fld K G p z h) : ∃ T φ S, Str' K p h.rep T φ S := by
  obtain ⟨T, hT, hF⟩ := H.sct.fam hK
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have h0 : shift h.rep (((0 : ℤ) : ℝ) * p.r) = h.rep := by rw [Int.cast_zero, zero_mul]; exact N25_2Pin.shift_zero _
  have he := (N48_6Fin.stg_of H.sct hT R).eq0
  refine ⟨T, φ, S, hT, R, fun l hl => ?_, he, by rw [he]; exact (Run'.lin_strip R).1⟩
  have := H.chd 0 l
  rw [h0] at this
  exact (this (hT l hl).1 (hT l hl).2).1

/-- **Step 2.** -/
theorem nearStep : NearStep := by
  intro K G p z h hK _ _ H
  obtain ⟨T, φ, S, R⟩ := H.str hK
  obtain ⟨ψ, hψ⟩ := R.clk
  exact ⟨shift_valid (e := prj S) ψ hψ (fun _ => rfl) (Run'.run_valid R.run R.own), by rw [R.eq]; exact (Run'.lin_strip R.run).2⟩

end IGBlueprint.Lib.N53_4Fin
