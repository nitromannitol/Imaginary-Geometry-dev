import IGBlueprint.Lib.N28_2ArrayLaw
import IGBlueprint.Lib.N28_2HelperSample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0

/-- The actual reference coordinate sequence of one centered maximal
ray is read in the standard Borel countable code. -/
def rayCode (γ : Ray) : ℕ → PlaneCode := fun n => encodePlane (γ n)

def rayDecode (c : ℕ → PlaneCode) : Ray := fun n => decodePlane (c n)

theorem measurable_rayCode : Measurable rayCode :=
  measurable_pi_iff.2 fun n => measurable_encodePlane.comp (measurable_pi_apply n)

theorem measurable_rayDecode : Measurable rayDecode :=
  measurable_pi_iff.2 fun n => measurable_decodePlane.comp (measurable_pi_apply n)

/-- Conditional recruitment of the countable ordinary ray family in
one actual proper field, with the full centered maximal laws at each
specified dense seed and angle. -/
theorem exists_ordinary_array_with_kernel {V : Window} (hV : Greenian V) (hVtop : V ≠ ⊤)
    (hVConn : IsConnected (points V)) (k : ℝ) (hk : flowing k)
    (z : ℕ → ℂ) (θ : ℕ → ℝ) (hz : ∀ n, z n ∈ points V)
    (hW : ∀ n, Greenian (around V (z n))) (hWtop : ∀ n, around V (z n) ≠ ⊤)
    (hWConn : ∀ n, IsConnected (points (around V (z n)))) :
    ∃ K : ℕ→Kernel (Fld V) (ℕ→PlaneCode), ∃ hK : ∀ n,IsMarkovKernel (K n),
      letI := hK
      let P := (gffLaw V (fun _=>0))⊗ₘ arrayKernel K
      (∀ n,(gffLaw V (fun _=>0))⊗ₘ K n=
        (maximal (.flow k 0 0) (around V (z n)) (fun _=>θ n*chi k)).map
          (fun y=>(moveField V (-(z n)) (-(θ n*chi k)) y.2,rayCode y.1))) ∧
      OrdinaryFamily (.proper V (fun _ => 0)) k P z θ Prod.fst
        (fun x n => rayDecode (x.2 n)) := by
  let p := Seed.flow k 0 0
  let μ := gffLaw V (fun _ => 0)
  let μn (n : ℕ) := maximal p (around V (z n)) (fun _ => θ n * chi k)
  let H (n : ℕ) (y : MaxPair (around V (z n))) := moveField V (-(z n)) (-(θ n*chi k)) y.2
  have hH (n : ℕ) : Measurable (H n) := by
    have he : H n = fun y => SupercriticalConformalCovariance.ZBConformal.distPullback
        (around_translate_bij hVtop (z n)) (y.2 - regular (around V (z n)) (fun _ => θ n*chi k)) := by
      funext y
      exact moveField_translate_formula hVtop (z n) (θ n*chi k) y.2
    rw [he]
    exact (SupercriticalConformalCovariance.ZBConformal.measurable_distPullback _).comp
      ((N25_2.measurable_sub_fld _).comp measurable_snd)
  have hsample (n : ℕ) := reference_helper_sample hV hVtop hVConn (hz n) (hW n) (hWtop n)
    (hWConn n) (β := θ n) hk
  haveI (n : ℕ) : IsProbabilityMeasure (μn n) := (hsample n).1
  have hHlaw (n : ℕ) : (μn n).map (H n) = μ := by
    simpa only [H,μn,μ,neg_mul,Background.proper,Background.law,if_neg hVtop] using (hsample n).2.2.1.2
  haveI : IsProbabilityMeasure μ := N25_2.isProbabilityMeasure_gffLaw hV.2 locallyIntegrableOn_zero
  let J (n : ℕ) := (μn n).map (fun y => (H n y,rayCode y.1))
  have hJread (n : ℕ) : Measurable (fun y => (H n y,rayCode y.1)) :=
    (hH n).prodMk (measurable_rayCode.comp measurable_fst)
  haveI (n : ℕ) : IsProbabilityMeasure (J n) :=
    (Measure.isProbabilityMeasure_map_iff (hJread n).aemeasurable).2 inferInstance
  have hJfst (n : ℕ) : (J n).map Prod.fst = μ := by
    dsimp only [J]
    rw [Measure.map_map measurable_fst (hJread n)]
    exact hHlaw n
  let K (n : ℕ) := condDistrib Prod.snd Prod.fst (J n)
  haveI (n : ℕ) : IsMarkovKernel (K n) := inferInstanceAs (IsMarkovKernel (condDistrib Prod.snd Prod.fst (J n)))
  have hK (n : ℕ) : μ ⊗ₘ K n = J n := by
    rw [← hJfst n]
    have he := compProd_map_condDistrib (μ := J n) measurable_fst.aemeasurable measurable_snd.aemeasurable
    simpa only [Measure.map_id] using he
  let P := μ ⊗ₘ arrayKernel K
  have hArray := array_law μ K
  letI : IsProbabilityMeasure P := hArray.1
  let D : (ℕ → ℕ → PlaneCode) → (ℕ → Ray) := fun x n => rayDecode (x n)
  have hD : Measurable D := measurable_pi_iff.2 fun n => measurable_rayDecode.comp (measurable_pi_apply n)
  let κ := (arrayKernel K).map D
  have hPjoint : P.map (fun x => (x.1,D x.2)) = (P.map Prod.fst) ⊗ₘ κ := by
    rw [hArray.2.1]
    exact (Measure.compProd_map hD).symm
  have hGiven : Given P Prod.fst (fun x => D x.2) κ :=
    N21_2.given_of_compProd_ae measurable_fst.aemeasurable (hD.comp measurable_snd).aemeasurable κ hPjoint
  have hInd : IndependentOver P Prod.fst (fun x => D x.2) := by
    refine ⟨κ,hGiven,ae_of_all _ fun f => ?_⟩
    rw [show κ f = (Measure.infinitePi (fun n => K n f)).map D from Kernel.map_apply _ hD _]
    change iIndepFun (fun n (r : ℕ → Ray) => r n) ((Measure.infinitePi (fun n => K n f)).map
      (fun x n => rayDecode (x n)))
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_rayDecode)]
    exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hfit := (hsample 0).2.1
  refine ⟨K,inferInstance,hK,?_⟩
  change OrdinaryFamily (.proper V (fun _=>0)) k P z θ Prod.fst (fun x n=>rayDecode (x.2 n))
  refine ⟨hk,hfit,hArray.1,⟨measurable_fst.aemeasurable,?_⟩,?_,hInd⟩
  · change P.map Prod.fst = if V = ⊤ then _ else μ
    rw [if_neg hVtop]
    exact hArray.2.1
  · intro n
    have hjoint : P.map (fun x => (x.1,x.2 n)) = J n := (hArray.2.2.2 n).trans (hK n)
    let R (y : Fld V × (ℕ → PlaneCode)) : MaxPair (around V (z n)) :=
      (rayDecode y.2,moveField (around V (z n)) (z n) (θ n*chi k) y.1)
    have hCont := (maximal_reference_law (ordinary_seed_calibration hk).1
      (show properData (around V (z n)) (fun _ => θ n*chi k) from
        ⟨hW n,hWConn n,by simpa only [sub_self] using (around_translate_bij hVtop (z n)).2.mapsTo (hz n),
          hWtop n,fun _ _ => InnerProductSpace.harmonicAt_const _⟩)).2.2
    have hRmeas : Measurable R := by
      have hbij : SupercriticalConformalCovariance.IsConformalBijection
          (fun x : ℂ => x+z n) (around V (z n)) V := by
        refine ⟨(differentiable_id.add_const _).differentiableOn,?_,?_,?_⟩
        · exact around_translate_back hVtop (z n)
        · intro x hx y hy he; exact add_right_cancel he
        · intro x hx; refine ⟨x-z n,?_,sub_add_cancel _ _⟩
          exact (around_translate_bij hVtop (z n)).2.mapsTo hx
      obtain ⟨F,_,hF,_,_⟩ := N4_6FieldCompose.pullAdd_rule hbij.1 hbij.2.injOn hbij.2.mapsTo
        (continuousOn_const (c := θ n*chi k))
      refine (measurable_rayDecode.comp measurable_snd).prodMk ((?_ : Measurable (moveField (around V (z n)) (z n) (θ n*chi k))).comp measurable_fst)
      apply LQGMetric.measurable_distOn_iff.2
      intro φ
      simp only [moveField,hF]
      exact (LQGMetric.measurable_distOn_apply _).add_const _
    have hRlaw : (J n).map R = μn n := by
      dsimp only [J]
      rw [Measure.map_map hRmeas (hJread n)]
      have he : R ∘ (fun y => (H n y,rayCode y.1)) =ᵐ[μn n] id := by
        filter_upwards [hCont] with y hy
        exact Prod.ext (funext fun i => decodePlane_encode (hy i)) (moveField_translate_inverse hVtop (z n) (θ n*chi k) y.2)
      rw [Measure.map_congr he,Measure.map_id]
    refine ⟨hz n,(measurable_rayDecode.comp ((measurable_pi_apply n).comp measurable_snd)).aemeasurable,?_⟩
    simp only [Background.proper,if_neg hVtop,zero_add,show p.σ = chi k from rfl]
    have hM : Measurable (fun x : Fld V × (ℕ → ℕ → PlaneCode) => R (x.1,x.2 n)) :=
      hRmeas.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
    refine ⟨hM.aemeasurable,?_⟩
    change P.map (R ∘ fun x => (x.1,x.2 n)) = μn n
    rw [← Measure.map_map hRmeas (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)),hjoint,hRlaw]

/-- Existential ordinary-family interface for the consumers that do
not need to retain the exact product of the original seed kernels. -/
theorem exists_ordinary_array {V : Window} (hV : Greenian V) (hVtop : V ≠ ⊤)
    (hVConn : IsConnected (points V)) (k : ℝ) (hk : flowing k)
    (z : ℕ → ℂ) (θ : ℕ → ℝ) (hz : ∀ n, z n ∈ points V)
    (hW : ∀ n, Greenian (around V (z n))) (hWtop : ∀ n, around V (z n) ≠ ⊤)
    (hWConn : ∀ n, IsConnected (points (around V (z n)))) :
    ∃ (P : Measure (Fld V × (ℕ → ℕ → PlaneCode))),
      OrdinaryFamily (.proper V (fun _ => 0)) k P z θ Prod.fst
        (fun x n => rayDecode (x.2 n)) := by
  obtain ⟨K,hK,hFam⟩ := exists_ordinary_array_with_kernel hV hVtop hVConn k hk z θ hz hW hWtop hWConn
  letI := hK
  exact ⟨_,hFam.2⟩

end IGBlueprint.Lib.N28_2
