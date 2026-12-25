import MoT.S13GJ
import MoT.S13S1E

/-!
# 13.G, part K: a side of the outer ray which is one component, with the inner ray in it

`W` is the outer ray, `a` the inner ray, pasted into the side `s` of `W`, and this side is ONE piece `p`. `oneList` is its list. In the chart of `p` the inner
ray is the chord `Piece.branch p a`. If the lists `D` of the two sectors at `a` are tame and matched, then the field of `p` with this chord is a weld
(`inner_weld`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.Sk13
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open scoped ENNReal

namespace MoT.S13G

variable {γ : ℝ} {R : Measure ℂ → HField} {h : HField} {W a : Curve} {s : Side} {p : Piece} {D f : Side → CutData}

/-- The field of the piece `p` in its chart. -/
abbrev fld (γ : ℝ) (h : HField) (p : Piece) : HField := chg γ hWin (localCoord p.F) h

/-- The list with the single piece `p`. -/
def oneList (γ : ℝ) (h : HField) (p : Piece) : CutData := ⟨fun _ => 0, fun _ => p, RawChain.single (fld γ h p)⟩

theorem oneList_of (hp : Pc W s p) (hone : ∀ p', Pc W s p' → p'.U = p.U) :
    (oneList γ h p).Of γ half (walls (sideOf s)) (RawChain.single (h, fun _ : Fin 1 => W)) := by
  have h0 : ∀ m, ((oneList γ h p).out m).isSome → m = 0 := fun m hm => by
    obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    exact (single_eq e).1
  refine ⟨fun m l g e => ⟨0, h, _, rfl, hp, (single_eq e).2.symm⟩, fun m m' hm hm' _ _ => (h0 m hm).trans (h0 m' hm').symm, fun i l k c e p' hp' => ?_,
    fun m m' hm hm' => ?_⟩
  · obtain ⟨rfl, e'⟩ := single_eq e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact ⟨0, rfl, rfl, (hone p' hp').symm⟩
  · rw [h0 m hm, h0 m' hm']
    simp

theorem inner_one {n : ℕ} (c : Fin n → Curve) (j : Fin n) :
    Sk13.inner (oneList γ h p) (RawChain.single (h, c)) j = RawChain.single (fld γ h p, fun _ => Piece.branch p (c j)) := by
  funext m
  by_cases hm : m = 0
  · subst hm; rfl
  · simp [Sk13.inner, oneList, RawChain.single, hm]

/-! ## The inner ray in the chart -/

theorem branch_good (hc : Good W) (hy : Pasted W a s) (hp : Pc W s p) : Good (Piece.branch p a) := by
  have A := S13S1.Host.arc_branch hc hy hp
  have S := (S13S1.Host.strip hc hp).2
  obtain ⟨q, hq, hs, -, -, -, e1, e2⟩ := S13S1.Host.pocket hc hp
  obtain ⟨he, hx, -⟩ := (hy.2.2.2.1 q hq hs).1
  have k1 := (N17_2Step.firstTime_spec he).2
  have k2 := (N17_2Step.firstTime_spec hx).2
  rw [← e1] at k1
  rw [← e2] at k2
  refine ⟨A.simple', ?_, ?_, A.sub⟩
  · exact S (A.sub (N9_8.run_mem_trace _ 0)) N6_6.pt_zero_mem_closure_half (A.start.trans k1)
  · exact S (A.sub (N9_8.run_mem_trace _ 1)) N4_5.pole_mem_closure_half (A.finish.trans k2)

/-- The chart of a piece carries its real ray into the real ray. -/
theorem chart_shore (hp : Pc W s p) {z : Sph} (hz : z ∈ shore s) : p.F z ∈ shore s := by
  obtain ⟨⟨-, m0, m1⟩, hr⟩ := out hp
  rcases shore_cases hz with rfl | ⟨x, hx, rfl⟩
  · rw [m1]; exact ray_mem_shore s (time_b hp s)
  rcases hx.eq_or_lt with h0 | h0
  · have : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left (sign_ne s)
    rw [this, show realPt 0 = pt 0 by simp [realPt], m0]; exact ray_mem_shore s (time_a hp s)
  · have h1 := hr.2.2.2.2.2.2 _ h0
    rw [sign_mul] at h1
    rw [h1]
    have h2 : p.u s (s.sign * x) ∈ Ioo (p.a s) (p.b s) := hr.2.2.2.2.2.1 ▸ mem_image_of_mem _ h0
    exact ray_mem_shore s ⟨(times hp s).1.trans h2.1.le, h2.2.le.trans (times hp s).2.2⟩

/-- The times of the inner ray off the real ray stay dense in the chart. -/
theorem dense_branch (hc : Good W) (hy : Pasted W a s) (hp : Pc W s p) (hd : Dense1 a s) : Dense1 (Piece.branch p a) s := by
  have A := S13S1.Host.arc_branch hc hy hp
  obtain ⟨θ, η, K⟩ := A.clocks (S13S1.Host.strip hc hp)
  intro t₁ t₂ h0 h12 h1
  have m1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨h0, h12.le.trans h1⟩
  have m2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h12.le, h1⟩
  obtain ⟨r, hr, hn⟩ := hd (θ t₁) (θ t₂) (A.le.trans (K.t m1).1) (K.m m1 m2 h12) ((K.t m2).2.trans A.le')
  have hr' := (⟨(K.t m1).1.trans hr.1.le, hr.2.le.trans (K.t m2).2⟩ : r ∈ Icc _ _)
  have h3 := K.t' hr'
  refine ⟨η r, ⟨(K.m.lt_iff_lt m1 h3).1 (by rw [K.inv' r hr']; exact hr.1), (K.m.lt_iff_lt h3 m2).1 (by rw [K.inv' r hr']; exact hr.2)⟩, fun h4 => hn ?_⟩
  have h5 := K.run _ h3
  rw [K.inv' r hr'] at h5
  rw [← h5]; exact chart_shore hp h4

/-- A time of a bank is in the unit interval. -/
theorem bank_time {F : SphereMap} {τ : Side} {C : Curve} {a b : ℝ} {u : ℝ → ℝ} (h : RunsAlong F τ C a b u) {x : ℝ} (hx : 0 < x) : u x ∈ Icc (0 : ℝ) 1 := by
  have h1 : u x ∈ Ioo a b := h.2.2.2.2.2.1 ▸ mem_image_of_mem _ hx
  exact ⟨h.1.trans h1.1.le, h1.2.le.trans h.2.2.1⟩

/-- **Matching passes to the inner cut.** -/
theorem matched_nested (ha : a.Simple) (ha' : Good (Piece.branch p a)) (hinj : InjOn p.F (closure half))
    (hf : NestedCut γ (oneList γ h p) (RawChain.single (fld γ h p, fun _ => Piece.branch p a)) D f)
    (hD : ∀ σ m, ((D σ).out m).isSome → (D σ).idx m = 0 ∧ ∃ t t', RunsAlong ((D σ).piece m).F σ.opp a t t' (((D σ).piece m).u σ.opp))
    (hM : Matched γ (D .left) .right (D .right) .left) : Matched γ (f .left) .right (f .right) .left := by
  have ho := hf.out
  have info : ∀ σ m, ((f σ).out m).isSome → (f σ).idx m = 0 ∧ Pc (Piece.branch p a) σ ((f σ).piece m) := fun σ m hm => by
    obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', k, c, h1, h2, -⟩ := (hf.cut σ).1 m l g e
    obtain ⟨h4, h5⟩ := single_eq h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj h5
    exact ⟨h4, h2⟩
  have hpos : ∀ σ τ m x, bankPos γ (f σ).out τ m x = bankPos γ (D σ).out τ m x := fun σ τ m x => by rw [ho σ]
  refine ⟨fun m x hm hx => ?_, fun m x hm hx => ?_, fun m m' x y hm hm' hx hy => ?_⟩
  · rw [hpos]; exact hM.1 m x (ho .left ▸ hm) hx
  · rw [hpos]; exact hM.2.1 m x (ho .right ▸ hm) hx
  · rw [hpos, hpos]
    refine Iff.trans ?_ (hM.2.2 m m' x y (ho .left ▸ hm) (ho .right ▸ hm') hx hy)
    obtain ⟨i1, p1⟩ := info .left m hm
    obtain ⟨i2, p2⟩ := info .right m' hm'
    obtain ⟨j1, t1, t1', r1⟩ := hD .left m (ho .left ▸ hm)
    obtain ⟨j2, t2, t2', r2⟩ := hD .right m' (ho .right ▸ hm')
    rw [i1, i2, j1, j2]
    refine and_congr Iff.rfl ?_
    have q1 := (inn p1).2
    have q2 := (inn p2).2
    have c1 := hf.chart .left m (ho .left ▸ hm)
    have c2 := hf.chart .right m' (ho .right ▸ hm')
    have real : ∀ v : ℝ, realPt v ∈ closure half := N9_8.realPt_mem_closure_half
    have e1 := q1.2.2.2.2.2.2 x hx
    have e2 := q2.2.2.2.2.2.2 y hy
    have e3 := r1.2.2.2.2.2.2 x hx
    have e4 := r2.2.2.2.2.2.2 y hy
    have k1 := c1 (real (Side.left.opp.sign * x))
    have k2 := c2 (real (Side.right.opp.sign * y))
    have w1 : (Piece.branch p a).run (((f .left).piece m).u .right x) ∈ closure half := ha'.2.2.2 (mem_image_of_mem _ (bank_time q1 hx))
    have w2 : (Piece.branch p a).run (((f .right).piece m').u .left y) ∈ closure half := ha'.2.2.2 (mem_image_of_mem _ (bank_time q2 hy))
    have g1 : a.run (((D .left).piece m).u .right x) = p.F ((Piece.branch p a).run (((f .left).piece m).u .right x)) :=
      e3.symm.trans (k1.trans (congrArg p.F e1))
    have g2 : a.run (((D .right).piece m').u .left y) = p.F ((Piece.branch p a).run (((f .right).piece m').u .left y)) :=
      e4.symm.trans (k2.trans (congrArg p.F e2))
    constructor
    · intro e
      exact ha (bank_time r1 hx) (bank_time r2 hy) (g1.trans ((congrArg (fun t => p.F ((Piece.branch p a).run t)) e).trans g2.symm))
    · intro e
      rw [e, g2] at g1
      exact ha'.1 (bank_time q1 hx) (bank_time q2 hy) (hinj w1 w2 g1.symm)

/-! ## The area in the chart -/

theorem area_rule (hA : AreaReadings γ h) {φ : ℂ → ℂ} (hφ : Conf φ hWin hWin) (V : Window) (ψ : ℂ → ℂ) (hψ : Conf ψ V hWin) (B : Set ℂ)
    (hB : B ⊆ points V) (hm : MeasurableSet B) : qArea γ (chg γ V ψ (chg γ hWin φ h)) B = qArea γ (chg γ hWin φ h) (ψ '' B) := by
  have h1 : MeasurableSet (ψ '' B) := hm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)
  rw [chg_comp γ hφ hψ, hA.chart V _ (hφ.comp hψ) B hB hm, hA.chart hWin φ hφ _ ((image_mono hB).trans hψ.maps.image_subset) h1, image_image]
  rfl

theorem branch_null (hc : Good W) (hy : Pasted W a s) (hp : Pc W s p) (hA : AreaReadings γ h) (hn : qArea γ h a.finiteTrace = 0) :
    qArea γ (fld γ h p) (Piece.branch p a).finiteTrace = 0 := by
  have A := S13S1.Host.arc_branch hc hy hp
  have hm : MeasurableSet ((Piece.branch p a).finiteTrace ∩ points hWin) :=
    ((N9_8.isClosed_trace _).preimage OnePoint.continuous_coe).measurableSet.inter hWin.isOpen.measurableSet
  rw [S13R1.qArea_inter, hA.chart hWin _ (half_chart hp).1 _ inter_subset_right hm]
  refine measure_mono_null ?_ hn
  rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
  have h1' : pt z ∈ (Piece.branch p a).trace := h1
  have h3 := mem_image_of_mem p.F h1'
  rw [A.img] at h3
  rw [(chart_fin (out hp).1 (half_chart hp).2).1 z h2] at h3
  obtain ⟨t, ht, e⟩ := h3
  exact ⟨t, ⟨A.le.trans ht.1, ht.2.trans A.le'⟩, e⟩

/-- **The weld in the side `s` of the outer ray.** -/
theorem inner_weld (hc : Good W) (hy : Pasted W a s) (hp : Pc W s p)
    (hf : NestedCut γ (oneList γ h p) (RawChain.single (fld γ h p, fun _ => Piece.branch p a)) D f) (hT : ∀ σ, Tame γ (D σ).out)
    (hD : ∀ σ m, ((D σ).out m).isSome → (D σ).idx m = 0 ∧ ∃ t t', RunsAlong ((D σ).piece m).F σ.opp a t t' (((D σ).piece m).u σ.opp))
    (hM : Matched γ (D .left) .right (D .right) .left) (hd : Dense1 a s) (hA : AreaReadings γ h) (hn : qArea γ h a.finiteTrace = 0)
    (recover : ∀ t : ℝ, 0 < t → R (qArea γ (chg γ hWin (mulChart t) (fld γ h p))) = chg γ hWin (mulChart t) (fld γ h p)) :
    ∃ ray seam, Weldable γ R ⟨fld γ h p, Piece.branch p a, ray, seam⟩ := by
  have hg := branch_good hc hy hp
  have hM' := matched_nested (N5_3Fin.good_pasted hy).1 hg (S13S1.Host.strip hc hp).2 hf hD hM
  have H : ∀ σ, Side1 γ (fld γ h p) (Piece.branch p a) σ (f σ) := fun σ => ⟨hg, hf.cut σ, hf.out σ ▸ hT σ⟩
  have hM2 : Matched γ (f s) s.opp (f s.opp) s := by
    cases s
    · exact hM'
    · exact matched_symm hM'
  exact weld_of (H s) (H s.opp) hM2 (dense_branch hc hy hp hd) (area_rule hA (half_chart hp).1) recover (branch_null hc hy hp hA hn)

end MoT.S13G
