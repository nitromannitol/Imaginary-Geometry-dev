import IGBlueprint.Lib.N30_4FinCurObs

/-!
# Node 30.4: the records of the two stops of one ray

`oN`: the integer of the ray at the first stop. `R1_eq`, `R2_eq`: the records with all integers. `field_eq`: both runs have the
same field. `geom`: between the stops the ray only sees points of the closed ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n : ℕ} {Ω : Type} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {i : Fin n} {k : ℕ} {s₀ ρ : ℝ} {c : ℂ}

/-- The integer of the ray at the time `a`. -/
def oN (d : Survey n) (g : Fin n → Ray) (i : Fin n) (a : ℝ) : ℤ := Request.origin d.b.U d.z g [⟨i, .cut a, true⟩]

/-- The entry of the ray at the time `a`, turned by `N`. -/
def eN (g : Fin n → Ray) (i : Fin n) (N : ℤ) (a : ℝ) : Fin n × RayCut × Bool × Ray :=
  (i, .cut a, true, Ray.addIndex (fun k => (g i k).absolute a) (-N))

theorem origin_cons (g : Fin n → Ray) (a : ℝ) (b : Bool) (l : RequestList n) :
    Request.origin d.b.U d.z g (⟨i, .cut a, b⟩ :: l) = oN d g i a := by
  unfold oN Request.origin
  simp only [List.find?_cons]
  rfl

theorem report_two (g : Fin n → Ray) (a e : ℝ) (b b' : Bool) :
    Request.report d.b.U d.z g [⟨i, .cut a, b⟩, ⟨i, .cut e, b'⟩] .all = [eN g i (oN d g i a) a, eN g i (oN d g i a) e] := by
  unfold Request.report
  rw [origin_cons]
  rfl

theorem report_one (g : Fin n → Ray) (a : ℝ) (b : Bool) :
    Request.report d.b.U d.z g [⟨i, .cut a, b⟩] .all = [eN g i (oN d g i a) a] := by
  unfold Request.report
  rw [origin_cons]
  rfl

theorem list1 (x : Ω) : List.ofFn ((run1 h γ i k s₀).s x) = [⟨i, .cut (sg d γ i k s₀ x), false⟩] := by
  simp [run1, snocRun, run0, List.ofFn_succ, Fin.snoc]

theorem list2 (x : Ω) : List.ofFn ((run2 h γ i k s₀ ρ c).s x) =
    [⟨i, .cut (sg d γ i k s₀ x), false⟩, ⟨i, .cut (tT d γ i k s₀ ρ c x), false⟩] := by
  simp [run2, run1, snocRun, run0, List.ofFn_succ, Fin.snoc]

theorem R1_eq (x : Ω) : (run1 h γ i k s₀).R x = [eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (sg d γ i k s₀ x)] := by
  show Request.report d.b.U d.z (γ x) (List.ofFn _) .all = _
  rw [list1, report_one]

theorem R2_eq (x : Ω) : (run2 h γ i k s₀ ρ c).R x = [eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (sg d γ i k s₀ x),
    eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (tT d γ i k s₀ ρ c x)] := by
  show Request.report d.b.U d.z (γ x) (List.ofFn _) .all = _
  rw [list2, report_two]

theorem origin1 (x : Ω) : (run1 h γ i k s₀).origin x = oN d (γ x) i (sg d γ i k s₀ x) := by
  show Request.origin d.b.U d.z (γ x) (List.ofFn _) = _
  rw [list1, origin_cons]

theorem origin2 (x : Ω) : (run2 h γ i k s₀ ρ c).origin x = oN d (γ x) i (sg d γ i k s₀ x) := by
  show Request.origin d.b.U d.z (γ x) (List.ofFn _) = _
  rw [list2, origin_cons]

theorem field_eq : (run1 h γ i k s₀).field = (run2 h γ i k s₀ ρ c).field := funext fun x => by
  show shift (h x) (-(((run1 h γ i k s₀).origin x : ℤ) : ℝ) * d.p.r) = shift (h x) (-(((run2 h γ i k s₀ ρ c).origin x : ℤ) : ℝ) * d.p.r)
  rw [origin1, origin2]

theorem seen1 (x : Ω) : (⋃ j, ((run1 h γ i k s₀).s x j).seen d.b.U d.z (γ x)) =
    (RayCut.cut (sg d γ i k s₀ x)).pointsSeen d.b.U (d.z i) (γ x i) := by
  have h0 : (run1 h γ i k s₀).s x 0 = ⟨i, .cut (sg d γ i k s₀ x), false⟩ := snoc_last (ρ := run0 h γ) x
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    rw [Subsingleton.elim j 0, h0] at hj; exact hj
  · intro hw; exact ⟨0, by rw [h0]; exact hw⟩

theorem seen2 (x : Ω) : (⋃ j, ((run2 h γ i k s₀ ρ c).s x j).seen d.b.U d.z (γ x)) =
    (RayCut.cut (sg d γ i k s₀ x)).pointsSeen d.b.U (d.z i) (γ x i) ∪
      (RayCut.cut (tT d γ i k s₀ ρ c x)).pointsSeen d.b.U (d.z i) (γ x i) := by
  have h1 : (run2 h γ i k s₀ ρ c).s x (Fin.last 1) = ⟨i, .cut (tT d γ i k s₀ ρ c x), false⟩ := snoc_last x
  have h0 : (run2 h γ i k s₀ ρ c).s x (Fin.castSucc 0) = ⟨i, .cut (sg d γ i k s₀ x), false⟩ :=
    (snoc_s x 0).trans (snoc_last (ρ := run0 h γ) x)
  ext w
  rw [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [h1]; exact fun hj => Or.inr hj
    · rw [Subsingleton.elim j 0, h0]; exact fun hj => Or.inl hj
  · rintro (hw | hw)
    · exact ⟨Fin.castSucc 0, by rw [h0]; exact hw⟩
    · exact ⟨Fin.last 1, by rw [h1]; exact hw⟩

/-- **Between the stops the ray only sees points of the closed ball.** -/
theorem geom {x : Ω} (h1 : Reg (run1 h γ i k s₀) x) (h2 : Reg (run2 h γ i k s₀ ρ c) x) :
    (run2 h γ i k s₀ ρ c).complement x ≤ (run1 h γ i k s₀).complement x ∧
      points ((run1 h γ i k s₀).complement x) \ Metric.closedBall c ρ ⊆ points ((run2 h γ i k s₀ ρ c).complement x) := by
  have hg := h1.rg i
  have hG : γ x i k ∈ Good := (hg.adm k).good
  have p1 := h1.points_complement
  have p2 := h2.points_complement
  change _ = points d.b.U \ ⋃ j, ((run1 h γ i k s₀).s x j).seen d.b.U d.z (γ x) at p1
  change _ = points d.b.U \ ⋃ j, ((run2 h γ i k s₀ ρ c).s x j).seen d.b.U d.z (γ x) at p2
  rw [seen1] at p1
  rw [seen2] at p2
  constructor
  · show points _ ⊆ points _
    rw [p1, p2]
    exact sdiff_subset_sdiff_right subset_union_left
  · rw [p1, p2]
    rintro w ⟨⟨hw, hw1⟩, hw2⟩
    refine ⟨hw, ?_⟩
    rintro (hw3 | hw3)
    · exact hw1 hw3
    · have e1 : (RayCut.cut (sg d γ i k s₀ x)).pointsSeen d.b.U (d.z i) (γ x i) = _ := sn_level hg (sg_le x)
      have e2 : (RayCut.cut (tT d γ i k s₀ ρ c x)).pointsSeen d.b.U (d.z i) (γ x i) = _ := sn_level hg (tT_le x)
      rw [e1] at hw1
      rw [e2] at hw3
      obtain ⟨v, hv, rfl⟩ := hw3
      rcases hv with hv | ⟨u, hu, rfl⟩
      · exact hw1 ⟨v, Or.inl hv, rfl⟩
      · by_cases h3 : u ≤ sg d γ i k s₀ x
        · exact hw1 ⟨_, Or.inr ⟨u, h3, rfl⟩, rfl⟩
        · refine hw2 (mem_closedBall_iff_norm.2 ?_)
          have := tx_ball (ρ := ρ) (w := d.z i - c) hG.2.1 (not_le.1 h3) hu
          rwa [add_sub_assoc]

end IGBlueprint.Lib.N30_4FinCur
