import IGBlueprint.Lib.N63_3FinHst
import IGBlueprint.Lib.N63_3FinBCrv
import IGBlueprint.Lib.N11_1FinFinA

/-!
# Node 63.3, assembly: a curve with the stem of `u` and the tail of the bank of a host is the completion of `u`

`Joins K u q g s`: a curve which begins with the stem of `u` and ends with the tail of the bank of the target `q`, behind a point where the two stems have
joined, is the completion of `u`. The stem of `q` is read as the first part of the bank, so no ray from `q` occurs. `joins_ae`: this holds for each clean host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (part_finish)

variable {d : Host} {s : Side} {f : ℝ → Sph}

/-- The part of an arc up to its first point off the open half-plane. -/
theorem through_arc {R T₀ : ℝ} (hf : ContinuousOn f (Icc 0 R)) (hc : ∀ t ∈ Icc 0 R, f t ∈ closure half) (h0 : 0 < T₀) (h1 : T₀ ≤ R)
    (hin : ∀ T ∈ Ico 0 T₀, f T ∈ half) (hT : f T₀ ∉ half) : (arc f 0 R).through (frontier half) = arc f 0 T₀ := by
  have hR : 0 < R := h0.trans_le h1
  have hop : ∀ {x : Sph}, x ∈ frontier half ↔ x ∈ closure half ∧ x ∉ half := fun {x} => by rw [N17_2Far.isOpen_half.frontier_eq]; rfl
  obtain ⟨τ, h2, h3, h4, h5⟩ := N11_1FinFin.through_spec (F := fun x => f (0 + (R - 0) * x)) (arc_cont hR.le hf) (A := frontier half) isClosed_frontier
  have h6 : T₀ / R ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 h1⟩
  have h7 : T₀ / R = τ := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases h2.2.eq_or_lt with e | e
      · rw [e] at h; exact absurd h (not_lt.2 h6.2)
      · refine (hop.1 (h4 e)).2 (hin _ ⟨by have := h2.1; nlinarith, ?_⟩)
        have := (lt_div_iff₀ hR).1 h; linarith
    · refine h3 _ h6 h (hop.2 ?_)
      rw [show 0 + (R - 0) * (T₀ / R) = T₀ by rw [sub_zero, zero_add, mul_div_cancel₀ _ hR.ne']]
      exact ⟨hc _ ⟨h0.le, h1⟩, hT⟩
  refine h5.trans ?_
  rw [← h7]
  refine N1_2.ofFun_congr fun x _ => ?_
  beta_reduce
  congr 1; field_simp; ring

/-- A curve which is a plane ray near each time rests on no interval. -/
theorem mov_of_plane {T₀ : ℝ} (h1 : T₀ ≤ 1) (h : ∀ T ∈ Ioo (0 : ℝ) 1, Plane d s f T) : Mov f 0 T₀ := by
  intro x hx y hy hxy
  by_contra hn
  push Not at hn
  set m := (x + y) / 2 with hm
  have hm1 : m ∈ Ioo (0 : ℝ) 1 := ⟨by have := hx.1; linarith, by have := hy.2; linarith⟩
  obtain ⟨l, v, ⟨⟨δ, hδ, -, -, hi, -⟩, -⟩, T₁, hT, t₁, φ, H⟩ := h m hm1
  have hc := H.cont m ⟨le_rfl, hT.le⟩
  have h2 : ∀ᶠ r in 𝓝[Icc m T₁] m, φ r < v + δ := hc.eventually (gt_mem_nhds (by rw [H.lo]; linarith))
  have h3 : 𝓝[>] m ≤ 𝓝[Icc m T₁] m := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hT]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
  obtain ⟨r, h4, h5⟩ := ((h2.filter_mono h3).and (Ioo_mem_nhdsGT (lt_min hT (show m < y by linarith)))).exists
  have h6 : r ∈ Icc m T₁ := ⟨h5.1.le, (h5.2.trans_le (min_le_left _ _)).le⟩
  have e1 := H.eq r h6
  have e2 := H.eq m ⟨le_rfl, hT.le⟩
  have h7 : φ m < φ r := H.mono ⟨le_rfl, hT.le⟩ h6 h5.1
  rw [H.lo] at e2 h7
  have h8 : f r = f m := (hn r ⟨by linarith [h5.1], (h5.2.trans_le (min_le_right _ _)).le⟩).trans (hn m ⟨by linarith, by linarith⟩).symm
  have h9 : pt ((ray d l s).pos (φ r)) = pt ((ray d l s).pos v) := e1.symm.trans ((congrArg d.outC h8).trans e2)
  have := hi ⟨by linarith, h4.le⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h9)
  linarith

/-- The bank of the target `q`, seen below. -/
abbrev bnk (K : ℝ) (q : ℂ) (g : HField) (s : Side) : Curve := (geometricBanks K .bare q g s).map (coverOut q)

/-- **A curve with the stem of `u` and the tail of the bank of `q` is the completion of `u`.** -/
def Joins (K : ℝ) (u q : ℂ) (g : HField) (s : Side) : Prop :=
  let a := outwardArrival K .bare u (s.θ+π) g
  let Y := bnk K q g s
  ∀ (X : Curve), ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q' ∈ Ioo (0 : ℝ) 1, X.through (frontier half) = a.stem → (X.part 0 p).trace ⊆ half → (Y.part 0 q').trace ⊆ half →
    a.stem.after (X.part 0 p) = (Y.through (frontier half)).after (Y.part 0 q') → X.part p 1 = Y.part q' 1 → X = completed a

theorem joins_ae (hB : BankStep) (hP : PlaneStep) (hR : ReturnStep) (hH : HostStep) (I : Inp) (I₁ : N63_1Fin.Statement) (I₂ : N62_6Fin.Goal62_6)
    {u : ℂ} (hu : u ∈ H) : Every fun d => ∀ s, (arr d u s).regularHit ∧ Joins d.K u d.q d.g s := by
  intro K z L R hK hRy
  filter_upwards [hB I I₁ K z L R hK hRy, hP I I₁ K z L R hK hRy, hR I u hu K z L R hK hRy, hH I I₁ I₂ u hu K z L R hK hRy] with h k1 k2 k3 k4
  intro i j hc s
  replace k1 := k1 i j hc s; replace k2 := k2 i j hc s; replace k3 := k3 i j hc s; replace k4 := k4 i j hc s
  have hdK : (hst K z L R h i j).K = K := rfl
  generalize hst K z L R h i j = d at *
  subst hdK
  dsimp only at k3 k4
  obtain ⟨q1, -, T₀, hT₀, t1, t2, -⟩ := k1
  obtain ⟨hreg, z1, -⟩ := k3
  refine ⟨hreg, fun X p hp q' hq' x1 x2 x3 x4 x5 => ?_⟩
  set a := arr d u s with ha
  have hqe : T₀ ≤ qe d s := hT₀.2.trans (by unfold qe; split_ifs <;> norm_num)
  have hze : (1 : ℝ) ≤ ze a := by unfold ze; have : (0 : ℝ) ≤ a.turns := Nat.cast_nonneg _; linarith
  have eY : bnk d.K d.q d.g s = arc (qr d s) 0 (qe d s) := q1.eq.trans (N1_2.ofFun_congr fun x _ => by rw [sub_zero, zero_add])
  have eC : completed a = arc (zr a) 0 (ze a) := z1.eq.trans (N1_2.ofFun_congr fun x _ => by rw [sub_zero, zero_add])
  have eB := through_arc q1.cont q1.sub hT₀.1 hqe t1 t2
  rw [eC]
  refine ext_eq (F := frontier half) (G := half) (T₀ := T₀) (A := a.stem) (Y := bnk d.K d.q d.g s) q1.cont z1.cont hT₀.1 hqe hze (fun t ht => ite_eq_left ht.2)
    rfl (mov_of_plane hT₀.2 k2.1) eY x1 (by rw [eY, eB]) (fun h => ?_) ?_ hp hq' x2 x3 (by rw [x4, eY, eB]) x5 fun p₁ hp₁ T₁ hT₁ φ hφ => ?_
  · have h2 : a.stem.finish = realPt a.x := hreg.1.2.2
    rw [h2] at h
    obtain ⟨w, hw, e⟩ := h
    have e2 : w = (a.x : ℂ) := OnePoint.coe_injective e
    rw [e2] at hw
    exact absurd (show 0 < ((a.x : ℂ)).im from hw) (by simp)
  · obtain ⟨κ, -, -, -, k5, -, k6, -⟩ := arc_clock hT₀.1 (q1.cont.mono (Icc_subset_Icc le_rfl hqe))
    have := k6 T₀ ⟨hT₀.1.le, le_rfl⟩
    rw [k5] at this
    show (arc (qr d s) 0 T₀).run 1 ∉ half
    rw [this]; exact t2
  · obtain ⟨ψ, h2, -⟩ := k4 p₁ hp₁ T₀ T₁ φ hT₁ hT₀.2 t2 (fun T hT => t1 T ⟨hT₁.1.trans hT.1.le, hT.2⟩) hφ
    exact ⟨ψ, h2⟩

end IGBlueprint.Lib.N63_3Fin
