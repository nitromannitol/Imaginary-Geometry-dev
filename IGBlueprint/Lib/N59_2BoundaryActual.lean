import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2LiteralMass
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N21_2PullRestrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
namespace IGBlueprint.Lib.N59_2

/-- Two literal boundary readings on a nonempty open interval coincide. -/
theorem boundary_value_unique {U : Window} {h : Fld U} {J : Set ℝ} (hJ : IsOpen J) (hN : J.Nonempty)
    {a b : ℝ} (ha : boundaryValue h J a) (hb : boundaryValue h J b) : a=b := by
  obtain ⟨K,hK,hKH,hKJ,φ,hφ,hφm⟩ := literal_mass_one hJ hN
  have h1 := (ha K hK hKH hKJ (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩).2
  have h2 := (hb K hK hKH hKJ (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩).2
  simp only [hφm,mul_one] at h1 h2
  exact literal_constant_unique h1 h2

/-- Adding a constant to a field adds precisely that constant to its literal bank reading. -/
theorem boundary_value_shift {U : Window} {h : Fld U} {J : Set ℝ} {a : ℝ}
    (ha : boundaryValue h J a) (c : ℝ) : boundaryValue (shift h c) J (a+c) := by
  intro K hK hKH hKJ Φ hΦ hnorm
  obtain ⟨hs,hlim⟩ := ha K hK hKH hKJ Φ hΦ hnorm
  refine ⟨hs,hlim.congr' ?_⟩
  filter_upwards [hs] with n hn
  rw [N25_2Pin.shift_apply]
  have hmass := thin_asTest_mass (U:=U) (Φ n) (d:=(2:ℝ)^n) (by positivity) hn
  change (∫ z, asTest U (thinTest (Φ n) n) z)=∫ z,Φ n z at hmass
  unfold mass
  rw [hmass]
  ring

/-- Readings on nested charts are unique on any nonempty common open interval. -/
theorem boundary_value_nested_unique {U V : Window} {h : Fld U} {g : Fld V}
    (hVU : V≤U) (hg : g=restrictField V h) {J I₁ I₂ : Set ℝ}
    (hJ : IsOpen J) (hN : J.Nonempty) (hJ₁ : J⊆I₁) (hJ₂ : J⊆I₂)
    {a b : ℝ} (ha : boundaryValue h I₁ a) (hb : boundaryValue g I₂ b) : a=b := by
  obtain ⟨K,hK,hKH,hKJ,φ,hφ,hφm⟩ := literal_mass_one hJ hN
  obtain ⟨hsU,h1⟩ := ha K hK hKH (hKJ.trans hJ₁) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  obtain ⟨hsV,h2⟩ := hb K hK hKH (hKJ.trans hJ₂) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  simp only [hφm,mul_one] at h1 h2
  have hEq : ∀ᶠ n : ℕ in atTop, g (asTest V (thinTest φ n))=
      h (asTest U (thinTest φ n)) := by
    filter_upwards [hsU,hsV] with n hnU hnV
    rw [hg,N2_3R.restrictField_apply hVU]
    congr 1
    ext z
    rw [N2_3R.asTest_eq hVU]
    simp [N2_3R.incl,TestFunction.monoCLM_apply,hVU]
    exact (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnV z).trans
      (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnU z).symm
  have h2' := h2.congr' (hEq.mono fun n hn => congrArg (fun v : ℝ => v-b) hn)
  exact literal_constant_unique h1 h2'


/-- Nested half-disks of the same tip chart give the same two literal
bank readings. -/
theorem readsAtTip_unique {A : Curve} {k : ℝ} {P : SphereMap} {α : ℂ→ℝ} {h : HField}
    {b b' : Side→ℝ} (ha : A.readsAtTip k P α h b) (hb : A.readsAtTip k P α h b') : b=b' := by
  let x := A.driver
  let F := localCoord (P ∘ A.hydroChart)
  let L := fun z => α (localCoord A.hydroChart z)+A.hydroArg z
  let U (r : ℝ) := win (ball (x:ℂ) r∩H)
  let J (r : ℝ) (s : Side) := {y | s.sign*(y-x)∈Ioo 0 r}
  have hU (r : ℝ) : points (U r)=ball (x:ℂ) r∩H := (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq
  have hJ (r : ℝ) (hr : 0<r) (s : Side) : IsOpen (J r s) ∧ (J r s).Nonempty := by
    constructor
    · exact isOpen_Ioo.preimage (by fun_prop)
    · cases s
      · refine ⟨x-r/2,?_⟩
        change -(1:ℝ)*(x-r/2-x)∈Ioo 0 r
        constructor <;> linarith
      · refine ⟨x+r/2,?_⟩
        change (1:ℝ)*(x+r/2-x)∈Ioo 0 r
        constructor <;> linarith
  have hJsub {r t : ℝ} (hrt : r≤t) (s : Side) : J r s⊆J t s :=
    fun y hy => ⟨hy.1,hy.2.trans_le hrt⟩
  obtain ⟨-,r,hr,hi,hm,hL,hrd⟩ := ha
  obtain ⟨-,t,ht,hi',hm',hL',htd⟩ := hb
  have hcompare {r t : ℝ} (hr : 0<r) (hrt : r≤t)
      (hi : InjOn F (points (U t))) (hm : MapsTo F (points (U t)) H) (hL : Lift (points (U t)) F L)
      {c c' : Side→ℝ}
      (h₁ : ∀ s, boundaryValue (coordField (U t) F L (chi k) h) (J t s) (c s))
      (h₂ : ∀ s, boundaryValue (coordField (U r) F L (chi k) h) (J r s) (c' s)) :
      c=c' := by
    have hrt' : U r≤U t := by
      change points (U r)⊆points (U t)
      rw [hU,hU]
      exact inter_subset_inter_left _ (ball_subset_ball hrt)
    have hD : DifferentiableOn ℂ F (points (U t)) := fun z hz =>
      (differentiableAt_of_deriv_ne_zero (hL.2 z hz).1).differentiableWithinAt
    have hrestrict : coordField (U r) F L (chi k) h=restrictField (U r) (coordField (U t) F L (chi k) h) :=
      (N21_2.restrictField_pullAdd (U:=hWin) hrt' hD hi (show MapsTo F (points (U t)) (points hWin) from hm) (continuousOn_const.mul hL.1) h).symm
    funext s
    exact boundary_value_nested_unique hrt' hrestrict (hJ r hr s).1 (hJ r hr s).2
      (hJsub hrt s) subset_rfl (h₁ s) (h₂ s)
  rcases le_total r t with hrt|htr
  · exact (hcompare hr hrt hi' hm' hL' htd hrd).symm
  · exact hcompare ht htr hi hm hL hrd htd

end IGBlueprint.Lib.N59_2
