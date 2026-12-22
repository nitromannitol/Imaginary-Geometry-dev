import IGBlueprint.Lib.N10_9TsFinA

/-!
# Node 10.9: the collapse of the two ends

`clipBand V` is continuous on the sphere (`continuous_clip`), and two different points with the same image are both
below the band or both above it (`clip_fib`). So an open pattern which is a union of fibres is the inverse image of an
open pattern (`push`); the patterns of the good views are of this kind (`fib_PM`, `fib_PS`, `fib_PrP`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin.Ts

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low high_exch low_exch)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Values -/

theorem clip_lo {V : ℝ} {p : Sph} (hp : ¬ high (-V) p) : clipBand V p = pt 0 := by
  unfold clipBand
  refine ite_eq_left ?_
  by_cases h : low (-V) p
  · exact Or.inl h
  · exact Or.inr ⟨hp, h⟩

theorem clip_hi {V : ℝ} (hV : 0 < V) {p : Sph} (hp : ¬ low V p) : clipBand V p = pole := by
  unfold clipBand
  rw [ite_eq_right, ite_eq_left]
  · by_cases h : high V p
    · exact Or.inl h
    · exact Or.inr ⟨h, hp⟩
  · rintro (h | h)
    · exact hp (low_mono (by linarith) h)
    · exact hp (not_high_low (by linarith) h.1)

/-- The formula in the band. -/
def wf (V : ℝ) (z : ℂ) : ℂ := (((Real.log ‖z‖ + V) / (V - Real.log ‖z‖) : ℝ) : ℂ) * (z / ‖z‖)

theorem high_pt {ℓ : ℝ} {z : ℂ} (hz : z ≠ 0) : high ℓ (pt z) ↔ ℓ < Real.log ‖z‖ :=
  ⟨fun h => h.elim (fun e => absurd e (OnePoint.coe_ne_infty _)) fun h => h.2,
    fun h => Or.inr ⟨fun e => hz (OnePoint.coe_injective e), h⟩⟩

theorem low_pt {ℓ : ℝ} {z : ℂ} (hz : z ≠ 0) : low ℓ (pt z) ↔ Real.log ‖z‖ < ℓ :=
  ⟨fun h => h.elim (fun e => absurd (OnePoint.coe_injective e) hz) fun h => h.2,
    fun h => Or.inr ⟨OnePoint.coe_ne_infty _, h⟩⟩

theorem clip_mid {V : ℝ} {z : ℂ} (hz : z ≠ 0) (h1 : -V < Real.log ‖z‖) (h2 : Real.log ‖z‖ < V) :
    clipBand V (pt z) = pt (wf V z) := by
  have a1 := (high_pt hz).2 h1
  have a2 := (low_pt hz).2 h2
  unfold clipBand
  rw [ite_eq_right, ite_eq_right]
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
    have e : cis (value (pt z)).arg = z / ‖z‖ := by
      rw [eq_div_iff hn, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z
    rw [e]; rfl
  · rintro (h | h)
    · exact high_not_low h a2
    · exact h.2 a2
  · rintro (h | h)
    · exact high_not_low a1 h
    · exact h.1 a1

/-- A point is below, above or in the band. -/
theorem band_cases (V : ℝ) (p : Sph) : ¬ high (-V) p ∨ ¬ low V p ∨
    ∃ z : ℂ, z ≠ 0 ∧ p = pt z ∧ -V < Real.log ‖z‖ ∧ Real.log ‖z‖ < V := by
  by_cases h1 : high (-V) p
  · by_cases h2 : low V p
    · refine Or.inr (Or.inr ?_)
      have h3 : p ≠ pole := fun e => high_not_low (Or.inl e) h2
      have h4 : p ≠ pt 0 := fun e => high_not_low h1 (Or.inl e)
      obtain ⟨z, rfl⟩ : ∃ z : ℂ, p = pt z := ⟨value p, (N17_2Chart.pt_value h3).symm⟩
      have hz : z ≠ 0 := fun e => h4 (by rw [e])
      exact ⟨z, hz, rfl, (high_pt hz).1 h1, (low_pt hz).1 h2⟩
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-- **The collapse commutes with the exchange of the ends.** -/
theorem clip_exch {V : ℝ} (hV : 0 < V) (p : Sph) : clipBand V (exchange p) = exchange (clipBand V p) := by
  rcases band_cases V p with h | h | ⟨z, hz, rfl, h1, h2⟩
  · rw [clip_lo h, N6_3.exchange_zero, clip_hi hV fun h' => h (low_exch.1 h')]
  · rw [clip_hi hV h, N6_3.exchange_pole, clip_lo fun h' => h (by simpa using high_exch.1 h')]
  · have hz' : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
    have e : Real.log ‖-z⁻¹‖ = -Real.log ‖z‖ := by rw [norm_neg, norm_inv, Real.log_inv]
    have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
    have h3 : Real.log ‖z‖ + V ≠ 0 := by linarith
    have h4 : V - Real.log ‖z‖ ≠ 0 := by linarith
    have hw : wf V z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (div_ne_zero h3 h4)) (div_ne_zero hz hn)
    rw [clip_mid hz h1 h2, N6_3.exchange_pt hz, N6_3.exchange_pt hw, clip_mid hz' (by linarith) (by linarith)]
    congr 1
    unfold wf
    rw [e, norm_neg, norm_inv]
    have h3' : ((Real.log ‖z‖ : ℝ) : ℂ) + (V : ℂ) ≠ 0 := by exact_mod_cast h3
    have h4' : (V : ℂ) - ((Real.log ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
    have h5' : (V : ℂ) + ((Real.log ‖z‖ : ℝ) : ℂ) ≠ 0 := by rwa [add_comm]
    push_cast
    rw [sub_neg_eq_add]
    field_simp
    ring

/-! ### Continuity -/

theorem clip_cont_low {V : ℝ} {p : Sph} (hp : low V p) : ContinuousAt (clipBand V) p := by
  have h0 : p ≠ pole := fun e => high_not_low (Or.inl e) hp
  by_cases h1 : low (-V) p
  · refine (continuousAt_const (y := pt 0)).congr ?_
    filter_upwards [(N14_1.isOpen_low (-V)).mem_nhds h1] with x hx
    exact (clip_lo fun h => high_not_low h hx).symm
  · obtain ⟨z, rfl⟩ : ∃ z : ℂ, p = pt z := ⟨value p, (N17_2Chart.pt_value h0).symm⟩
    have hz : z ≠ 0 := fun e => h1 (Or.inl (by rw [e]))
    have h2 := (low_pt hz).1 hp
    show ContinuousAt (clipBand V) ((z : ℂ) : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    have hc : ContinuousAt (fun z : ℂ => pt (((max 0 (Real.log ‖z‖ + V) / (V - Real.log ‖z‖) : ℝ) : ℂ) * (z / ‖z‖))) z := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      have hl : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
        (continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz)
      refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) ?_
      · exact (continuousAt_const.max (hl.add continuousAt_const)).div (continuousAt_const.sub hl) (by linarith)
      · exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
          (by simpa using hz)
    refine hc.congr ?_
    have hl : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
      (continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz)
    filter_upwards [hl.eventually (gt_mem_nhds h2), isOpen_ne.mem_nhds hz] with x hx hx0
    show _ = clipBand V (pt x)
    rcases lt_or_ge (-V) (Real.log ‖x‖) with h | h
    · rw [clip_mid hx0 h hx, max_eq_right (by linarith)]; rfl
    · rw [clip_lo fun h' => absurd ((high_pt hx0).1 h') (not_lt.2 h), max_eq_left (by linarith)]
      simp

/-- **The collapse is continuous.** -/
theorem continuous_clip {V : ℝ} (hV : 0 < V) : Continuous (clipBand V) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : low V p
  · exact clip_cont_low hp
  · have h1 : high (-V) p := by_contra fun h => hp (not_high_low (by linarith) h)
    have e : clipBand V = exchange ∘ clipBand V ∘ exchange := funext fun x => by
      show _ = exchange (clipBand V (exchange x))
      rw [clip_exch hV, N3_2.exchange_exchange]
    rw [e]
    exact N17_2Rev.continuous_exchange.continuousAt.comp
      ((clip_cont_low (low_exch.2 h1)).comp N17_2Rev.continuous_exchange.continuousAt)

/-! ### Fibres -/

theorem norm_wf {V : ℝ} {z : ℂ} (hz : z ≠ 0) (h1 : -V < Real.log ‖z‖) (h2 : Real.log ‖z‖ < V) :
    ‖wf V z‖ = (Real.log ‖z‖ + V) / (V - Real.log ‖z‖) := by
  unfold wf
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self hn, mul_one, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith) (by linarith))]

/-- **The fibres of the collapse.** -/
theorem clip_fib {V : ℝ} (hV : 0 < V) {p p' : Sph} (h : clipBand V p = clipBand V p') :
    p = p' ∨ (¬ high (-V) p ∧ ¬ high (-V) p') ∨ (¬ low V p ∧ ¬ low V p') := by
  have hne : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  have hmid : ∀ z : ℂ, z ≠ 0 → -V < Real.log ‖z‖ → Real.log ‖z‖ < V → 0 < ‖wf V z‖ := fun z hz h1 h2 => by
    rw [norm_wf hz h1 h2]; exact div_pos (by linarith) (by linarith)
  have hm0 : ∀ z : ℂ, z ≠ 0 → -V < Real.log ‖z‖ → Real.log ‖z‖ < V → pt (wf V z) ≠ pt 0 := fun z hz h1 h2 e =>
    norm_pos_iff.1 (hmid z hz h1 h2) (OnePoint.coe_injective e)
  rcases band_cases V p with a | a | ⟨z, hz, rfl, h1, h2⟩ <;>
    rcases band_cases V p' with b | b | ⟨z', hz', rfl, h1', h2'⟩
  · exact Or.inr (Or.inl ⟨a, b⟩)
  · rw [clip_lo a, clip_hi hV b] at h; exact absurd h hne
  · rw [clip_lo a, clip_mid hz' h1' h2'] at h; exact absurd h.symm (hm0 _ hz' h1' h2')
  · rw [clip_hi hV a, clip_lo b] at h; exact absurd h.symm hne
  · exact Or.inr (Or.inr ⟨a, b⟩)
  · rw [clip_hi hV a, clip_mid hz' h1' h2'] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [clip_lo b, clip_mid hz h1 h2] at h; exact absurd h (hm0 _ hz h1 h2)
  · rw [clip_hi hV b, clip_mid hz h1 h2] at h; exact absurd h (OnePoint.coe_ne_infty _)
  · left
    rw [clip_mid hz h1 h2, clip_mid hz' h1' h2'] at h
    have e : wf V z = wf V z' := OnePoint.coe_injective h
    have e1 := congrArg norm e
    rw [norm_wf hz h1 h2, norm_wf hz' h1' h2', div_eq_div_iff (by linarith) (by linarith)] at e1
    have e2 : Real.log ‖z‖ = Real.log ‖z'‖ := by
      have : 2 * V * (Real.log ‖z‖ - Real.log ‖z'‖) = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have e3 : ‖z‖ = ‖z'‖ := Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hz') e2
    unfold wf at e
    rw [e3] at e
    have hn : ((‖z'‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz'
    rw [e2] at h1 h2
    have h5 : (((Real.log ‖z'‖ + V) / (V - Real.log ‖z'‖) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_pos (by linarith) (by linarith)).ne'
    have h6 := mul_left_cancel₀ h5 e
    rw [div_left_inj' hn] at h6
    rw [h6]

theorem fib_wd {V A : ℝ} (hV : 0 < V) (hA : A < V) {p p' : Sph} (h : clipBand V p = clipBand V p') (hp : p ∈ Wd A) :
    p = p' := by
  rcases clip_fib hV h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (high_mono (by linarith) hp.1) h
  · exact absurd (low_mono hA.le hp.2) h

theorem fib_high {V ℓ : ℝ} (hV : 0 < V) (h1 : -V ≤ ℓ) (h2 : ℓ < V) {p p' : Sph} (h : clipBand V p = clipBand V p')
    (hp : high ℓ p) : high ℓ p' := by
  rcases clip_fib hV h with rfl | ⟨h, -⟩ | ⟨-, h⟩
  · exact hp
  · exact absurd (high_mono h1 hp) h
  · exact by_contra fun hn => h (not_high_low h2 hn)

theorem fib_low {V ℓ : ℝ} (hV : 0 < V) (h1 : -V < ℓ) (h2 : ℓ ≤ V) {p p' : Sph} (h : clipBand V p = clipBand V p')
    (hp : low ℓ p) : low ℓ p' := by
  rcases clip_fib hV h with rfl | ⟨-, h⟩ | ⟨h, -⟩
  · exact hp
  · exact not_high_low h1 h
  · exact absurd (low_mono h2 hp) h

/-! ### Patterns of the view -/

/-- **An open union of fibres comes from an open set.** -/
theorem push {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) {O : Set X} (hO : IsOpen O) (hs : ∀ x x', f x = f x' → x ∈ O → x' ∈ O) :
    ∃ O' : Set Y, IsOpen O' ∧ ∀ x, f x ∈ O' ↔ x ∈ O := by
  refine ⟨(f '' Oᶜ)ᶜ, ((hO.isClosed_compl.isCompact).image hf).isClosed.isOpen_compl, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact by_contra fun hn => h ⟨x, hn, rfl⟩
  · rintro ⟨x', hx', e⟩
    exact hx' (hs x x' e.symm h)

/-- Unions of fibres of the collapse. -/
def Fib (V : ℝ) (O : Set Tr) : Prop := ∀ x x' : Tr, clipBand V x.1 = clipBand V x'.1 →
  clipBand V x.2.1 = clipBand V x'.2.1 → clipBand V x.2.2 = clipBand V x'.2.2 → x ∈ O → x' ∈ O

theorem push_tr {V : ℝ} (hV : 0 < V) {O : Set Tr} (hO : IsOpen O) (hs : Fib V O) :
    ∃ O' : Set Tr, IsOpen O' ∧ ∀ x : Tr, (clipBand V x.1, clipBand V x.2.1, clipBand V x.2.2) ∈ O' ↔ x ∈ O := by
  have hc := continuous_clip hV
  refine push (f := fun x : Tr => (clipBand V x.1, clipBand V x.2.1, clipBand V x.2.2))
    ((hc.comp continuous_fst).prodMk ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
      (hc.comp (continuous_snd.comp continuous_snd)))) hO fun x x' h => ?_
  simp only [Prod.mk.injEq] at h
  exact hs x x' h.1 h.2.1 h.2.2

theorem push_pr {V : ℝ} (hV : 0 < V) {O : Set (Sph × Sph)} (hO : IsOpen O)
    (hs : ∀ x x' : Sph × Sph, clipBand V x.1 = clipBand V x'.1 → clipBand V x.2 = clipBand V x'.2 → x ∈ O → x' ∈ O) :
    ∃ O' : Set (Sph × Sph), IsOpen O' ∧ ∀ x : Sph × Sph, (clipBand V x.1, clipBand V x.2) ∈ O' ↔ x ∈ O := by
  have hc := continuous_clip hV
  refine push (f := fun x : Sph × Sph => (clipBand V x.1, clipBand V x.2))
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)) hO fun x x' h => ?_
  simp only [Prod.mk.injEq] at h
  exact hs x x' h.1 h.2

theorem Fib.union {V : ℝ} {O O' : Set Tr} (h : Fib V O) (h' : Fib V O') : Fib V (O ∪ O') :=
  fun x x' h1 h2 h3 hx => hx.imp (h x x' h1 h2 h3) (h' x x' h1 h2 h3)

/-- A pattern in the window is a union of fibres. -/
theorem fib_of_wd {V A : ℝ} (hV : 0 < V) (hA : A < V) {O : Set Tr}
    (h : ∀ x ∈ O, x.1 ∈ Wd A ∧ x.2.1 ∈ Wd A ∧ x.2.2 ∈ Wd A) : Fib V O := by
  rintro ⟨x, y, w⟩ ⟨x', y', w'⟩ h1 h2 h3 hx
  obtain ⟨a1, a2, a3⟩ := h _ hx
  have e1 : x = x' := fib_wd hV hA h1 a1
  have e2 : y = y' := fib_wd hV hA h2 a2
  have e3 : w = w' := fib_wd hV hA h3 a3
  rw [← e1, ← e2, ← e3]; exact hx

theorem fib_LpP {V A A' : ℝ} (hV : 0 < V) (h : A ≤ A') (hA : A' < V) (ρ : ℕ → ℝ) : Fib V (LpP A A' ρ) :=
  fib_of_wd hV hA fun _ hx => ⟨wd_mono h hx.1, hx.2.2.1, wd_mono h hx.2.1⟩

theorem fib_RtP {V g : ℝ} {Λ : Finset ℝ} (hg : 0 < g) (hV : 0 < V) (h : ∀ ℓ ∈ Λ, |ℓ| + g < V) : Fib V (RtP Λ g) := by
  rintro x x' h1 - h3 ⟨ℓ, hℓ, a1, a2⟩
  have h4 := h ℓ hℓ
  have h5 := abs_le.1 (le_refl |ℓ|)
  exact ⟨ℓ, hℓ, fib_high hV (by linarith [h5.1]) (by linarith [h5.2]) h1 a1,
    fib_low hV (by linarith [h5.1]) (by linarith [h5.2]) h3 a2⟩

theorem fib_OnP {V A : ℝ} (hV : 0 < V) (hA : A < V) {K : Set Sph} (hK : K ⊆ Wd A) : Fib V (OnP K) :=
  fib_of_wd hV hA fun _ hx => ⟨hK hx.1, hK hx.2.1, hK hx.2.2⟩

theorem fib_PM {q : Pr} {V : ℝ} (hg : 0 < q.g) (hV0 : 0 < V) (h : q.A ≤ q.A') (hV : q.A' < V)
    (hV' : ∀ ℓ ∈ q.Λ, |ℓ| + q.g < V) : Fib V (PM q) :=
  ((fib_LpP hV0 h hV _).union (fib_RtP hg hV0 hV')).union (fib_OnP hV0 (h.trans_lt hV) fun _ hx => hx.1)

theorem fib_PS {q : Pr} {V : ℝ} (hg : 0 < q.g) (hV0 : 0 < V) (h : q.A ≤ q.A') (hV : q.A' < V)
    (hV' : ∀ ℓ ∈ q.Λ, |ℓ| + q.g < V) (z : Side → Prop) (s : Side) : Fib V (PS q z s) := by
  refine ((fib_LpP hV0 h hV _).union (fib_RtP hg hV0 hV')).union (fib_OnP hV0 (h.trans_lt hV) ?_)
  split_ifs
  · exact fun _ hx => hx.1
  · rintro x (hx | hx)
    · exact hx.1
    · exact hx.1

theorem fib_PrP {V A δ : ℝ} (hV0 : 0 < V) (hV : A + 1 < V) (x x' : Sph × Sph) (h1 : clipBand V x.1 = clipBand V x'.1)
    (h2 : clipBand V x.2 = clipBand V x'.2) (hx : x ∈ PrP A δ) : x' ∈ PrP A δ := by
  obtain ⟨x, y⟩ := x
  obtain ⟨x', y'⟩ := x'
  have e1 : x = x' := fib_wd hV0 (by linarith) h1 hx.1
  have e2 : y = y' := fib_wd hV0 hV h2 hx.2.1
  rw [← e1, ← e2]; exact hx

end IGBlueprint.Lib.N10_9Fin.Ts
