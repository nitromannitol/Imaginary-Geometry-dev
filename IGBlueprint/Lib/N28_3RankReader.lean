import IGBlueprint.Lib.N28_3BankTransport
import IGBlueprint.Lib.N28_3TailEquality
import IGBlueprint.Lib.N28_3RayKernel
import IGBlueprint.Lib.N29_2FieldIndex

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- Read a conull property of an actual entrance pair in its conditional
ray kernel. The property need not define a globally Borel set. -/
theorem ae_conditional_ray_of_entrance {p : Seed} (hp : p.good)
    {Q : WPField p.r → Measure PlaneRay} (hQ : Given (entrance p) Prod.snd Prod.fst Q)
    {R : WPField p.r → PlaneRay → Prop} (hR : ∀ᵐ z ∂entrance p, R z.2 z.1) :
    ∀ᵐ h ∂wpField p.r, ∀ᵐ e ∂Q h, R h e := by
  haveI := N24_5.isProb_entrance hp
  obtain ⟨κ,hκ,hκQ,hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  let S : PlaneRay × WPField p.r ≃ᵐ WPField p.r × PlaneRay := MeasurableEquiv.prodComm
  have hR' : ∀ᵐ z ∂(entrance p).map S, R z.1 z.2 :=
    S.measurableEmbedding.ae_map_iff.2 hR
  change ∀ᵐ z ∂(entrance p).map (fun x => (x.2,x.1)), R z.1 z.2 at hR'
  rw [hlaw] at hR'
  have h := Measure.ae_ae_of_ae_compProd hR'
  rw [N24_5.map_snd_entrance hp] at hκQ h
  filter_upwards [h,hκQ] with y hy he
  rwa [← he]

/-- On the entrance law the selected logarithmic line has an exact dyadic
common translation. The translation depends on the regular field alone,
even when the actual conditional ray given that field is not a point mass. -/
theorem exists_covariant_entrance_line_aligned {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) :
    ∃ L : WPField p.r → PlaneRay → ℝ → ℂ,
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
        (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
        ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
        range (L (dyadicField p x.2) (dyadicRay x.1)) =
          (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L x.2 x.1) ∧
        (∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep → L x.2 x.1 = deck i ∘ x.1.tipLog) := by
  obtain ⟨J,L,hJ,hL,hform,hgood⟩ := exists_entrance_selected_line hp hk
  have hInvGood : ∀ᵐ x ∂entrance p,
      (dyadicRay x.1).generated ∧ ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
        (∀ t, Complex.exp (L (dyadicField p x.2) (dyadicRay x.1) t) = (dyadicRay x.1).η t) := by
    refine ae_of_ae_map (p := fun x : PlanePair p =>
      x.1.generated ∧ ProperLine (L x.2 x.1) ∧ (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t)) hInv.1 ?_
    rw [hInv.2]
    exact hgood.mono fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  have htrans := ae_selected_index_transport hp hInv J (hgood.mono fun x hx => hx.2.2.2)
  refine ⟨L,hL,?_⟩
  filter_upwards [hgood,hInvGood,htrans,(N24_5.isEntrance hp).2.2.1] with x hx hy hshift hcan
  obtain ⟨he,hprop,hη,hbank⟩ := hx
  obtain ⟨he',hprop',hη'⟩ := hy
  have hform₁ := hform x he (fun t => hη t ▸ Complex.exp_ne_zero _)
  have hform₂ := hform (dyadicJoint p x) he' (fun t => hη' t ▸ Complex.exp_ne_zero _)
  let c := Real.log 2
  let w := -(c : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I
  have hpointwise (t : ℝ) : L (dyadicField p x.2) (dyadicRay x.1) t = L x.2 x.1 (t+c)+w := by
    change L (dyadicJoint p x).2 (dyadicJoint p x).1 t = _
    rw [hform₂,hform₁]
    have h := selected_pointwise_viewedAt he c (J x) (J (dyadicJoint p x)) t
    change deck (J (dyadicJoint p x)) ((x.1.viewedAt c).tipLog t) =
      deck (J x) (x.1.tipLog (t+c)) + (-(c : ℂ) +
        ((fracTurn (x.1.U c)+(J (dyadicJoint p x) : ℝ)*fullTurn -
          (x.1.U c+(J x : ℝ)*fullTurn) : ℝ) : ℂ)*Complex.I) at h
    dsimp only [c] at h
    rw [hshift] at h
    change deck (J (dyadicJoint p x)) ((x.1.viewedAt c).tipLog t) =
      deck (J x) (x.1.tipLog (t+c)) + w
    convert h using 2 <;> simp [w,c] <;> ring
  have ha (i : ℤ) (hi : (x.1.addIndex i).aligned p x.2.rep) : L x.2 x.1 = deck i ∘ x.1.tipLog := by
    have hlim := IGBlueprint.Lib.N29_2.selectedBankRead_limit_of_aligned hp (⟨x.1,he⟩,x.2.rep) i hi
    have hlim' : Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((i : ℝ)*p.r)) :=
      hlim.congr fun n => (cutBankRead_zero he hcan.1 x.2.rep n).symm
    have hij := mul_right_cancel₀ (N21_2.seed_r_pos hp).ne' (tendsto_nhds_unique hbank hlim')
    have hji : J x = i := by exact_mod_cast hij
    rwa [hji] at hform₁
  refine ⟨he,hprop,hη,hprop',?_,ha⟩
  change range (L (dyadicField p x.2) (dyadicRay x.1)) = (fun z => z+w) '' range (L x.2 x.1)
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨L x.2 x.1 (t+c),mem_range_self _,(hpointwise t).symm⟩
  · rintro ⟨y,⟨t,rfl⟩,rfl⟩
    refine ⟨t-c,?_⟩
    rw [hpointwise,sub_add_cancel]

/-- On the entrance law the selected logarithmic line has an exact dyadic
common translation. The translation depends on the regular field alone,
even when the actual conditional ray given that field is not a point mass. -/
theorem exists_covariant_entrance_line {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) :
    ∃ L : WPField p.r → PlaneRay → ℝ → ℂ,
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
        (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
        ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
        range (L (dyadicField p x.2) (dyadicRay x.1)) =
          (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L x.2 x.1) := by
  obtain ⟨L,hL,hgood⟩ := exists_covariant_entrance_line_aligned hp hk hInv
  refine ⟨L,hL,?_⟩
  filter_upwards [hgood] with x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1⟩

end IGBlueprint.Lib.N28_3
