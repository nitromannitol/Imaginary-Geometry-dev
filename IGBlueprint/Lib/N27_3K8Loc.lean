import IGBlueprint.Lib.N27_3K8Ref
import IGBlueprint.Lib.N27_3K8Pair
import IGBlueprint.Lib.N25_1FinAsm

/-!
# Node 27.3, piece K8: the stopped rays given the field

`ray_local`: given the whole field, the law of the stopped ray with its lift is a function of the field in
`O`, in the plane and in every proper window. `two_ci`: the two stopped rays of a family have the product
rule given the field in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background}
  {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {V O : Window}

theorem Ob.le (hO : Ob b z V O) : O ≤ b.U := subset_closure.trans hO.inU.2

/-- The local data of one ray, with an integer read from the field in `O`. -/
theorem exists_rayLoc (hp : p.good) (hb : b.fits p) (hh : Measurable h) (hl : P.map h = b.law)
    (hs : RaySample b p P z θ h γ) (hO : Ob b z V O) {W : ℕ → Window} (hW : Wins O z W) :
    sees b h O ≤ observed (fun x => restrictField O (h x)) ∧ sees b h O ≤ observed h ∧
    ∃ N : Fld O → ℤ, Measurable N ∧ RayLoc b P h (around b.U z) γ (fun x => N (restrictField O (h x))) O W := by
  obtain ⟨r, ⟨F⟩, hFr⟩ := exists_fd hp hb hh hl
  have hle := F.le O hO.le
  have hne : (points O).Nonempty := ⟨z, hO.mem⟩
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · obtain ⟨hz, hγ, hs⟩ := hs
    have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact ⟨le_rfl, hle, fun _ => 0, measurable_const, rayLoc_proper F (exitLaws_of h22 hp
        (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hγ hs' hO.le hW⟩
  · have hr : r = p.r := hFr rfl
    subst hr
    have hr0 : 0 < p.r := N21_3Fin.r_pos hp
    refine ⟨?_, hle, fun f => -⌊f (unitTest O) / p.r⌋, ?_, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨_, N25_2Pin.measurable_pin_turns hne hr0 hB, rfl⟩
    · exact (Int.measurable_floor.comp ((LQGMetric.measurable_distOn_apply _).div_const _)).neg
    · obtain ⟨hz, hγ, hs⟩ := hs
      obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
      have hE := entLaws_of h21 hp
      have h4 := rayLoc_plane hp hE.pres hE.full hE.ray F hγ he hal hO.mem hW
        (N := fun x => -⌊restrictField O (h x) (unitTest O) / p.r⌋)
        (fun x => N25_2Pin.pin_turns hne hr0 _)
      rw [show around (Background.plane p.r).U z = ⊤ from around_top rfl z]
      exact h4

/-- **Locality of one ray.** -/
theorem ray_local (hp : p.good) (hb : b.fits p) (hh : Measurable h) (hl : P.map h = b.law)
    (hs : RaySample b p P z θ h γ) (hrg : ∀ᵐ x ∂P, Rg p (around b.U z) (γ x)) (hO : Ob b z V O)
    {C : Ω → RayPath} (hC : Measurable C)
    (hCe : ∀ᵐ x ∂P, C x = rayCode (Ray.stop (around b.U z) V (γ x))) {D : Set RayPath} (hD : MeasurableSet D) :
    AEStronglyMeasurable[observed fun x => restrictField O (h x)] (cp (observed h) P (C ⁻¹' D)) P := by
  obtain ⟨W, hW⟩ := exists_wins hO.mem
  obtain ⟨le1, le2, N, hN, S, -, hS, -, hST⟩ := exists_rayLoc hp hb hh hl hs hO hW
  have hf : Measurable[observed h] fun x => restrictField O (h x) :=
    (N25_2.measurable_restrictField hO.le).comp (comap_measurable h)
  have le3 : observed (fun x => restrictField O (h x)) ≤ observed h := hf.comap_le
  obtain ⟨k, hk⟩ := hW.cover (closure (points V)) hO.inO.1 hO.conn.closure (subset_closure hO.zero)
    fun w hw => mem_around.1 (hO.inO.2 hw)
  have hWk : insideCompactly (W k) (around b.U z) :=
    ⟨hW.cpt k, fun w hw => mem_around.2 (hO.le (hW.sub k w hw))⟩
  have hS' : LocS (observed h) (observed fun x => restrictField O (h x)) (S k) P := by
    refine (locS_iff le3 hh.comap_le).2 ⟨(hS k).1, fun D hD => ?_⟩
    exact (((locS_iff le2 hh.comap_le).1 (hS k)).2 D hD).mono le1
  have hL := (hS'.sup le3 hh.comap_le).cmp
  have hCm : Measurable[Com (S k ⊔ observed fun x => restrictField O (h x)) P] C := by
    refine measurable_com_congr (g := fun x => rayCode (cutRay V
      (((Ray.stop (around b.U z) (W k) (γ x)).addIndex (N (restrictField O (h x)))).addIndex
        (-N (restrictField O (h x)))))) ?_ ?_
    · filter_upwards [hCe, hrg] with x x1 x2
      rw [x1, addIndex_addIndex, add_neg_cancel, addIndex_zero',
        cutRay_eq (x2.adm_stop (hW.zero k) hWk).good,
        x2.stop_stop hO.zero hWk (subset_closure.trans hk)]
    · have h1 : Measurable[Com (S k ⊔ observed fun x => restrictField O (h x)) P]
          fun x => -N (restrictField O (h x)) := by
        refine Measurable.mono (?_ : Measurable[observed fun x => restrictField O (h x)] _)
          (le_sup_right.trans le_com) le_rfl
        exact (hN.comp (comap_measurable _)).neg
      have h2 := (hST k).mono (com_mono (sup_le_sup_left le1 (S k))) le_rfl
      exact measurable_rayCode.comp ((measurable_cutRay V).comp (measurable_addIndexP.comp (h1.prodMk h2)))
  exact ((locS_iff le3 hh.comap_le).1 hL).2 _ ⟨hC hD, hCm hD⟩

/-- **The product rule given the field in `O`.** -/
theorem two_ci (hp : p.good) (hh : Measurable h) {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {γ : Ω → Fin 2 → Ray}
    {V : Fin 2 → Window} (hf : RayFamily b p P z θ h γ) (hO : ∀ i, Ob b (z i) (V i) O)
    {C : Fin 2 → Ω → RayPath} (hC : ∀ i, Measurable (C i))
    (hCe : ∀ i, ∀ᵐ x ∂P, C i x = rayCode (Ray.stop (around b.U (z i)) (V i) (γ x i))) :
    TwoCI P (fun x => restrictField O (h x)) C := by
  intro D₀ D₁ hD₀ hD₁
  have hrg := ae_all_iff.1 (ae_rg h21 h22 hp hf)
  have hfm : Measurable[observed h] fun x => restrictField O (h x) :=
    (N25_2.measurable_restrictField (hO 0).le).comp (comap_measurable h)
  have le3 : observed (fun x => restrictField O (h x)) ≤ observed h := hfm.comap_le
  let D : Fin 2 → Set RayPath := ![D₀, D₁]
  have hD : ∀ i, MeasurableSet (D i) := Fin.forall_fin_two.2 ⟨hD₀, hD₁⟩
  have hL : ∀ i, cp (observed fun x => restrictField O (h x)) P (C i ⁻¹' D i) =ᵐ[P]
      cp (observed h) P (C i ⁻¹' D i) := fun i => by
    have h1 := ray_local hp hf.1 hh hf.2.2.1.2 (hf.2.2.2.1 i) (hrg i) (hO i) (hC i) (hCe i) (hD i)
    exact (condExp_condExp_of_le le3 hh.comap_le).symm.trans
      (condExp_of_aestronglyMeasurable' (hfm.comap_le.trans hh.comap_le) h1 integrable_condExp)
  have hK : ∀ i, MeasurableSet[cmp (observed fun x => (h x, γ x i)) P] (C i ⁻¹' D i) := fun i => by
    obtain ⟨F, hF, hFe⟩ := aemeasurable_stop (hrg i) (hO i).zero (hO i).exit.2.2
    refine ⟨hC i (hD i), {x | rayCode (F (γ x i)) ∈ D i},
      ⟨{y | rayCode (F y.2) ∈ D i}, (measurable_rayCode.comp (hF.comp measurable_snd)) (hD i), rfl⟩, ?_⟩
    filter_upwards [hCe i, hFe] with x x1 x2
    show C i x ∈ D i ↔ rayCode (F (γ x i)) ∈ D i
    rw [x1, x2]
  have hP := prod_rule' hh (fun i => (hf.2.2.2.1 i).2.1) hf.2.2.2.2 (fun i => C i ⁻¹' D i) hK
  have e1 : (⋂ i, C i ⁻¹' D i) = C 0 ⁻¹' D₀ ∩ C 1 ⁻¹' D₁ := by
    ext x; simp only [mem_iInter, Fin.forall_fin_two]; rfl
  rw [e1] at hP
  have h2 : cp (observed fun x => restrictField O (h x)) P (C 0 ⁻¹' D₀ ∩ C 1 ⁻¹' D₁) =ᵐ[P]
      P[fun x => cp (observed h) P (C 0 ⁻¹' D₀) x * cp (observed h) P (C 1 ⁻¹' D₁) x |
        observed fun x => restrictField O (h x)] := by
    refine (condExp_condExp_of_le le3 hh.comap_le).symm.trans (condExp_congr_ae ?_)
    filter_upwards [hP] with x hx
    rw [Fin.prod_univ_two] at hx; exact hx
  have h3 : AEStronglyMeasurable[observed fun x => restrictField O (h x)]
      (fun x => cp (observed h) P (C 0 ⁻¹' D₀) x * cp (observed h) P (C 1 ⁻¹' D₁) x) P := by
    have h4 := fun i => ray_local hp hf.1 hh hf.2.2.1.2 (hf.2.2.2.1 i) (hrg i) (hO i) (hC i) (hCe i) (hD i)
    exact (h4 0).mul (h4 1)
  have h5 : Integrable (fun x => cp (observed h) P (C 0 ⁻¹' D₀) x * cp (observed h) P (C 1 ⁻¹' D₁) x) P := by
    refine (cp_int (m := observed h) (C 1 ⁻¹' D₁)).bdd_mul (c := 1)
      (cp_int (m := observed h) (C 0 ⁻¹' D₀)).aestronglyMeasurable ?_
    filter_upwards [cp_bd (P := P) (m := observed h) (C 0 ⁻¹' D₀)] with x hx using hx
  have h6 := condExp_of_aestronglyMeasurable' (hfm.comap_le.trans hh.comap_le) h3 h5
  filter_upwards [h2, h6, hL 0, hL 1] with x x2 x6 x7 x8
  refine x2.trans (x6.trans ?_)
  exact (congrArg₂ (· * ·) x7 x8).symm

end IGBlueprint.Lib.N27_3K8
