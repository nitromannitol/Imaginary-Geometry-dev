import IGBlueprint.Lib.N28_2BankSeedChoice
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N4_6FieldCompose
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint QuantumZipper

/-- The actual prescribed dense physical list contains distinct
labels whose inverse chart coordinates approach the selected
real bank point. Selection is Borel in the chart family, and the
chosen approach regions are disjoint radial annuli. -/
theorem exists_bank_approach_labels {X : Type*} [MeasurableSpace X] {U V : Window}
    {z : ℕ→ℂ} (hz : denseList U z) {x r : ℝ} (hr : 0<r)
    (hV : H∩ball (x:ℂ) r⊆points V)
    (F : X→ℂ→ℂ) (hFd : ∀ a,DifferentiableOn ℂ (F a) (points V))
    (hFi : ∀ a,InjOn (F a) (points V)) (hFm : ∀ a,MapsTo (F a) (points V) (points U))
    (hF : ∀ w∈points V,Measurable fun a=>F a w) :
    ∃ i : X→ℕ→ℕ,Measurable i ∧
      ∃ w : X→ℕ→ℂ,Measurable w ∧ ∀ a,
        (∀ n,w a n∈H∩ball (x:ℂ) r ∧ F a (w a n)=z (i a n)) ∧
        Function.Injective (z∘i a) ∧ Tendsto (w a) atTop (𝓝 (x:ℂ)) := by
  let R := fun n : ℕ=>r/(2:ℝ)^(n+1)
  have hR (n : ℕ) : 0<R n := by dsimp [R];positivity
  have hRlt (n : ℕ) : R (n+1)<R n := by
    dsimp [R]
    rw [pow_succ (2:ℝ) (n+1)]
    have hpos : (0:ℝ)<2^(n+1) := by positivity
    apply (div_lt_div_iff_of_pos_left hr (by positivity) hpos).2
    linarith
  have hRr : ∀ n,R n≤r := by
    intro n
    dsimp [R]
    exact div_le_self hr.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hRAnti : StrictAnti R := strictAnti_nat_of_succ_lt hRlt
  let A (n : ℕ) := H∩{u : ℂ | dist u (x:ℂ)∈Ioo (R (n+1)) (R n)}
  have hAo (n : ℕ) : IsOpen (A n) := isOpen_H.inter (isOpen_Ioo.preimage (continuous_id.dist continuous_const))
  have hAV (n : ℕ) : A n⊆points V := fun u hu=>hV ⟨hu.1,hu.2.2.trans_le (hRr n)⟩
  have hAne (n : ℕ) : (A n).Nonempty := by
    let h := (R n+R (n+1))/2
    have hh : 0<h := by dsimp [h];linarith [hR n,hR (n+1)]
    refine ⟨(x:ℂ)+(h:ℂ)*Complex.I,?_,?_⟩
    · simpa [H,Complex.add_im,Complex.mul_im] using hh
    · change dist ((x:ℂ)+(h:ℂ)*Complex.I) (x:ℂ)∈Ioo (R (n+1)) (R n)
      rw [Complex.dist_eq,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,Complex.norm_I,mul_one]
      exact ⟨by dsimp [h];linarith [hRlt n],by dsimp [h];linarith [hRlt n]⟩
  let B (a : X) n := F a '' A n
  have hOpen (a : X) (n : ℕ) : IsOpen (B a n) ∧ (B a n).Nonempty ∧ B a n⊆points U :=
    ⟨SmallGammaGeodesics.CC.isOpen_image_conf (hAo n) ((hFd a).mono (hAV n)) ((hFi a).mono (hAV n)),
      (hAne n).image _,image_subset_iff.2 ((hFm a).mono_left (hAV n))⟩
  have hDis (a : X) : Pairwise (fun n m=>Disjoint (B a n) (B a m)) := by
    intro n m hne
    apply disjoint_left.2
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have huv := hFi a (hAV m hv) (hAV n hu) he
    subst v
    rcases lt_or_gt_of_ne hne with h|h
    · have hR' : R m≤R (n+1) := hRAnti.antitone (Nat.succ_le_of_lt h)
      linarith [hu.2.1,hv.2.2]
    · have hR' : R n≤R (m+1) := hRAnti.antitone (Nat.succ_le_of_lt h)
      linarith [hv.2.1,hu.2.2]
  let G (a : X) := Function.invFunOn (F a) (points V)
  have hG (u : ℂ) : Measurable fun a=>G a u :=
    N29_2.measurable_invFunOn_chart (fun a=>(hFd a).continuousOn) hFi hF u
  have hImage (u : ℂ) : MeasurableSet {a | u∈F a '' points V} := by
    simpa using N29_2.measurableSet_mem_chartImage_inter_closed (fun a=>(hFd a).continuousOn) hF isClosed_univ u
  have hMem (n j : ℕ) : MeasurableSet {a | z j∈B a n} := by
    rw [show {a | z j∈B a n}={a | z j∈F a '' points V}∩{a | G a (z j)∈A n} by
      ext a
      constructor
      · rintro ⟨u,hu,he⟩
        exact ⟨⟨u,hAV n hu,he⟩,by rw [←he,(hFi a).leftInvOn_invFunOn (hAV n hu)];exact hu⟩
      · rintro ⟨ha,hb⟩
        exact ⟨G a (z j),hb,Function.invFunOn_eq ha⟩]
    exact (hImage (z j)).inter (hG (z j) (hAo n).measurableSet)
  obtain ⟨i,hi,hChoose⟩ := measurable_bank_seeds hz B hMem (univ : Set X)
    (fun a _=>hOpen a) (fun a _=>hDis a)
  let w (a : X) (n : ℕ) := G a (z (i a n))
  have hwm (n : ℕ) : Measurable fun a=>w a n := by
    intro S hS
    rw [show (fun a=>w a n) ⁻¹' S=⋃ j : ℕ,{a | i a n=j}∩(fun a=>G a (z j)) ⁻¹' S by
      ext a
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro h;exact ⟨i a n,rfl,h⟩
      · rintro ⟨j,hj,h⟩;unfold w; rwa [hj]]
    exact MeasurableSet.iUnion fun j=>(measurableSet_eq_fun ((measurable_pi_apply n).comp hi) measurable_const).inter (hG (z j) hS)
  refine ⟨i,hi,w,measurable_pi_iff.2 hwm,fun a=>?_⟩
  obtain ⟨hmem,hinj⟩ := hChoose a (mem_univ a)
  have hw (n : ℕ) : w a n∈A n ∧ F a (w a n)=z (i a n) := by
    obtain ⟨u,hu,he⟩ := hmem n
    have hwEq : w a n=u := by unfold w G;rw [←he,(hFi a).leftInvOn_invFunOn (hAV n hu)]
    exact ⟨hwEq.symm ▸ hu,hwEq.symm ▸ he⟩
  refine ⟨fun n=>⟨⟨(hw n).1.1,(hw n).1.2.2.trans_le (hRr n)⟩,(hw n).2⟩,hinj,?_⟩
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
    simpa [R,div_eq_mul_inv,inv_pow,pow_succ] using (h.mul_const ((2:ℝ)⁻¹)).const_mul r
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _=>dist_nonneg) (fun n=>(hw n).1.2.2.le) hRlim

end IGBlueprint.Lib.N28_2
