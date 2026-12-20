import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4

/-- Every sufficiently small signed real point is in the closed sector
base. -/
theorem signed_real_mem_base {r : ℝ} (hr : 0<r) (s : Side) {t : ℝ}
    (ht : |t|<r) : realPt (s.sign*t)∈pt '' closure (halfDisk r) := by
  refine ⟨(s.sign*t:ℝ),N6_3Nest.cdisk_sub_closure hr ?_,rfl⟩
  constructor
  · simp
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    cases s <;> simp [Side.sign,ht.le]

/-- In a terminal chart, genuine real probes with reference coordinate
approaching zero escape every compact finite physical ball. -/
theorem terminal_real_escape {F : SphereMap} {r : ℝ} (hr : 0<r)
    (hc : ContinuousOn F (pt '' closure (halfDisk r))) (h0 : F (pt 0)=pole)
    (s : Side) (M : ℝ) :
    ∃ ε>0,∀ t : ℝ,|t|<ε → F (realPt (s.sign*t))∉pt '' closedBall (0:ℂ) M := by
  let K := pt '' closedBall (0:ℂ) M
  have hK : IsCompact K := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hKPole : pole∉K := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  let W := Ioo (-r) r
  let a (t : ℝ) := realPt (s.sign*t)
  have ha : Continuous a := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have haW : MapsTo a W (pt '' closure (halfDisk r)) := fun t ht => signed_real_mem_base hr s (abs_lt.2 ht)
  have hFc : ContinuousOn (F ∘ a) W := hc.comp ha.continuousOn haW
  have h0W : (0:ℝ)∈W := ⟨by linarith,hr⟩
  have hFc0 : ContinuousAt (F ∘ a) 0 := (hFc 0 h0W).continuousAt (isOpen_Ioo.mem_nhds h0W)
  have hval : (F ∘ a) 0=pole := by change F (realPt (s.sign*0))=pole; rw [mul_zero]; exact h0
  obtain ⟨ε,hε,hεK⟩ := Metric.eventually_nhds_iff.1 (hFc0.eventually_mem (by rw [hval]; exact hK.isClosed.isOpen_compl.mem_nhds hKPole))
  exact ⟨ε,hε,fun t ht => hεK (by simpa [Real.dist_eq] using ht)⟩

/-- A common dense subfamily supplies one arbitrarily late probe in both
physical charts, with the same signed reference coordinate. -/
theorem common_late_probe {F G : SphereMap} {r : ℝ} (hr : 0<r)
    (hF : ContinuousOn F (pt '' closure (halfDisk r))) (hG : ContinuousOn G (pt '' closure (halfDisk r)))
    (hF0 : F (pt 0)=pole) (hG0 : G (pt 0)=pole) (s : Side) (a b : ℕ→ℝ)
    (hd : Ioo 0 r ⊆ closure {t : ℝ | t∈Ioo 0 r ∧ F (realPt (s.sign*t))∈realPt '' range a ∧
      G (realPt (s.sign*t))∈realPt '' range b})
    (M : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ t∈Ioo 0 (min r δ),∃ i j : ℕ,F (realPt (s.sign*t))=realPt (a i) ∧
      G (realPt (s.sign*t))=realPt (b j) ∧ M < |a i| ∧ M < |b j| := by
  let S := {t : ℝ | t∈Ioo 0 r ∧ F (realPt (s.sign*t))∈realPt '' range a ∧ G (realPt (s.sign*t))∈realPt '' range b}
  obtain ⟨ε,hε,hFε⟩ := terminal_real_escape hr hF hF0 s M
  obtain ⟨ρ,hρ,hGρ⟩ := terminal_real_escape hr hG hG0 s M
  let d := min (min r δ) (min ε ρ)
  have hd0 : 0<d := lt_min (lt_min hr hδ) (lt_min hε hρ)
  have hdS : Ioo 0 d⊆Ioo 0 r := Ioo_subset_Ioo_right ((min_le_left _ _).trans (min_le_left _ _))
  have hmid : d/2∈Ioo 0 d := ⟨by linarith,by linarith⟩
  obtain ⟨t,htd,htS⟩ := mem_closure_iff.1 (hd (hdS hmid)) _ isOpen_Ioo hmid
  obtain ⟨⟨ti,⟨i,rfl⟩,hei⟩,⟨tj,⟨j,rfl⟩,hej⟩⟩ := htS.2
  have htε : |t|<ε := by rw [abs_of_pos htd.1]; exact htd.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htρ : |t|<ρ := by rw [abs_of_pos htd.1]; exact htd.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t,⟨htd.1,htd.2.trans_le (min_le_left _ _)⟩,i,j,hei.symm,hej.symm,?_,?_⟩
  · by_contra! h
    apply hFε t htε
    exact ⟨(a i:ℂ),by simpa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using h,hei⟩
  · by_contra! h
    apply hGρ t htρ
    exact ⟨(b j:ℂ),by simpa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using h,hej⟩

end IGBlueprint.Lib.N62_4
