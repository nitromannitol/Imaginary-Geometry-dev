import IGBlueprint.Lib.N79_1RulWstObs

/-!
# Step 1b of 79.1, part B: the driving function of one path up to the stop

`exists_v`: an injective path has a driving function `v` in its capacity clock, which is constant after the capacity of `c`.
`Fv.drv`: this is a chain in the sense of node 29.4. `Fv.chr`: the character of the force mean at a time before `c` is the character `cfAt` of IG I.
Only the order of the marks of the word is used, not that the word is legal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (fwdHull fwdMap)
open IGBlueprint.Lib.N44_2Fin (Fm)
open IGBlueprint.Lib.N29_8Fin (cap_strict chr chr_cf bR)
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW)

variable {a : HalfPath} {c t : ℝ≥0} {v : ℝ≥0 → ℝ}

/-- The path up to `c` in its capacity clock. -/
structure Fv (a : HalfPath) (c : ℝ≥0) (v : ℝ≥0 → ℝ) : Prop where
  val : a.valid
  inj : Function.Injective a.η
  cont : Continuous v
  zero : v 0 = 0
  hull : ∀ t ≤ c, Kf a t = fwdHull (rpath v) (a.cap t)
  mem : ∀ t ≤ c, v (a.cap t) ∈ Icc (a.edge .left t) (a.edge .right t)

/-- **The driving function up to the stop.** -/
theorem exists_v (ha : a.valid) (hi : Function.Injective a.η) (c : ℝ≥0) : ∃ (d v : ℝ≥0 → ℝ), a.driven d ∧ Continuous v ∧ v 0 = 0 ∧
    (∀ t ≤ c, Kf a t = fwdHull (rpath v) (a.cap t)) ∧ (∀ t ≤ c, v (a.cap t) = d t) ∧ ∀ u, a.cap c ≤ u → v u = v (a.cap c) := by
  obtain ⟨-, d, hd⟩ := (n29_3 a ha).2.2.2.2.2.2.2 hi
  obtain ⟨h0, ⟨b, hb, e1⟩, w, e2, h3⟩ := id hd
  have hr' : ∀ c, Icc 0 (a.cap c) ⊆ range a.cap := fun c => by
    have := intermediate_value_Icc (zero_le (a := c)) (cap_cont ha).continuousOn
    rw [cap_zero ha] at this
    exact this.trans (image_subset_range _ _)
  have hr := hr' c
  have hm : ∀ u : ℝ≥0, min u (a.cap c) ∈ Icc 0 (a.cap c) := fun u => ⟨zero_le, min_le_right _ _⟩
  set v : ℝ≥0 → ℝ := fun u => b (min u (a.cap c)) with hv
  have hvc : Continuous v := hb.comp_continuous (continuous_id.min continuous_const) fun u => hr (hm u)
  have hvt : ∀ t ≤ c, v (a.cap t) = d t := fun t ht => by
    simp only [hv, min_eq_left (cap_mono ha ht), e1, Function.comp_apply]
  have hbw : ∀ x ∈ range a.cap, b x = w x := by
    rintro _ ⟨t, rfl⟩
    exact congrFun (e1.symm.trans e2) t
  refine ⟨d, v, hd, hvc, ?_, fun t ht => ?_, hvt, fun u hu => ?_⟩
  · have := hvt 0 zero_le; rwa [cap_zero ha, h0] at this
  · have h4 := h3 t
    rw [ext_eq ha] at h4
    have hsub : ∀ s, fwdHull s (a.cap t) ⊆ QuantumZipper.H := fun s z hz => hz.1
    have h5 : fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) = fwdHull (rpath v) (a.cap t) := by
      have hlt : a.cap t < a.cap (c + 1) := cap_strict ha hi (ht.trans_lt (lt_add_one c))
      set v' : ℝ≥0 → ℝ := fun u => b (min u (a.cap (c + 1))) with hv'
      have hvc' : Continuous v' := hb.comp_continuous (continuous_id.min continuous_const) fun u => hr' _ ⟨zero_le, min_le_right _ _⟩
      have e3 : fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) = fwdHull (rpath v') (a.cap t) := by
        refine fwdHull_eq_of_eqOn (a.cap t).coe_nonneg (NNReal.coe_lt_coe.2 hlt) fun r hr1 => ?_
        have h8 : r.toNNReal ≤ a.cap (c + 1) := Real.toNNReal_le_iff_le_coe.2 hr1.2
        simp only [rpath, hv', min_eq_left h8]
        exact (hbw _ (hr' _ ⟨zero_le, h8⟩)).symm
      rw [e3]
      refine YuanCorollary13.fwdHull_eq_of_eqOn_Icc (hvc'.comp continuous_real_toNNReal) (hvc.comp continuous_real_toNNReal) (a.cap t).coe_nonneg fun r hr1 => ?_
      have h8 : r.toNNReal ≤ a.cap t := Real.toNNReal_le_iff_le_coe.2 hr1.2
      show b (min r.toNNReal _) = b (min r.toNNReal _)
      rw [min_eq_left (h8.trans hlt.le), min_eq_left (h8.trans (cap_mono ha ht))]
    rw [← h5]
    have h6 : Kf a t ⊆ QuantumZipper.H := fun z hz => hz.1
    ext z
    have h7 : z ∈ QuantumZipper.H \ Kf a t ↔ z ∈ QuantumZipper.H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) := by rw [h4]; rfl
    constructor
    · intro hz
      by_contra h8
      exact (h7.2 ⟨h6 hz, h8⟩).2 hz
    · intro hz
      by_contra h8
      exact (h7.1 ⟨hsub _ hz, h8⟩).2 hz
  · simp only [hv, min_eq_right hu, min_self]

theorem Fv.drv (h : Fv a c v) (ht : t ≤ c) : Drv a (rpath v) (fun s => v (a.cap s)) t where
  val := h.val
  c := h.cont.comp continuous_real_toNNReal
  z := by simp [rpath, h.zero]
  eq s _ := by simp [rpath]
  hullE s hs := h.hull s (hs.trans ht)
  mapE s hs := by
    have h1 := InteractingSLE.isMapOut_fwdMap (h.cont.comp continuous_real_toNNReal) (W := rpath v) (by simp [rpath, h.zero]) (a.cap s).coe_nonneg
    rw [← h.hull s (hs.trans ht)] at h1
    exact (mapOut h.val s).eqOn (IGBlueprint.Lib.N29_4Fin.hull h.val s) h1
  mem s hs := h.mem s (hs.trans ht)

variable {Ω : Type} {Q : ℝ≥0 → Ω → ℝ} {ω : Ω} {q : ℝ} {w : Word} {ψ : HTest}

theorem Fv.left (h : Fv a c fun u => Q u ω) (ho : w.ordered) (ht : t ≤ c) (i : Fin w.left.length) :
    geomLW Q (fun _ => w.xL) i (a.cap t) ω = VV a w t (.inl i) := by
  have hx : 0 ≤ Side.left.sign * xx w (Sum.inl i) := by
    have h2 : (w.left.get i).1 ≤ 0 := ho.2.1 i
    simp only [Side.sign, xx, Sum.elim_inl]; linarith
  have h1 := (h.drv ht).mark_eq (s := .left) le_rfl hx
  have e1 : (fun r => Side.left.sign * rpath (fun u => Q u ω) r) = Bessel.realPath (fun t ω => -Q t ω) ω := by
    funext r; simp [Side.sign, Bessel.realPath, rpath]
  have e2 : Side.left.sign * xx w (Sum.inl i) = -w.xL i := by simp [Side.sign, xx, Word.xL]
  rw [e1, e2] at h1
  unfold geomLW
  rw [← h1]
  simp [Side.sign, VV, sd]

theorem Fv.right (h : Fv a c fun u => Q u ω) (ho : w.ordered) (ht : t ≤ c) (i : Fin w.right.length) :
    geomRW Q (fun _ => w.xR) i (a.cap t) ω = VV a w t (.inr i) := by
  have hx : 0 ≤ Side.right.sign * xx w (Sum.inr i) := by
    have h2 : 0 ≤ (w.right.get i).1 := ho.2.2.2 i
    simp only [Side.sign, xx, Sum.elim_inr]; linarith
  have h1 := (h.drv ht).mark_eq (s := .right) le_rfl hx
  have e1 : (fun r => Side.right.sign * rpath (fun u => Q u ω) r) = Bessel.realPath Q ω := by
    funext r; simp [Side.sign, Bessel.realPath, rpath]
  have e2 : Side.right.sign * xx w (Sum.inr i) = w.xR i := by simp [Side.sign, xx, Word.xR]
  rw [e1, e2] at h1
  unfold geomRW
  rw [← h1]
  simp [Side.sign, VV, sd]

open InteractingSLE.Sec7.PocketTraversal in
/-- **The character at a time before the stop.** -/
theorem Fv.chr (h : Fv a c fun u => Q u ω) (hQ : ∀ ω, Continuous fun u => Q u ω) (ho : w.ordered) (ht : t ≤ c) (hs : a.survives ψ t) :
    charGaussian (Fm a q w (bR q w) t (Q (a.cap t) ω) ψ) (greenCov (a.exterior t) ψ ψ) =
      cfAt q Q (DomainMarkov.bheProc q w.ρL w.ρR Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR)) ψ 1 (fun _ => a.cap t) ω := by
  refine (chr_cf (q := q) (w := w) (ψ := ψ) (h.drv ht) hs (h.left ho ht) (h.right ho ht)
    (fun i => geomLW_le hQ (fun _ => w.xL) ω _ i) (fun i => le_geomRW hQ (fun _ => w.xR) ω _ i)
    (DomainMarkov.isBoundedHarmonicExtension_bheProc (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := Q) ω (a.cap t))).trans ?_
  rfl

end IGBlueprint.Lib.N79_1RulWst
