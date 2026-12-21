import IGBlueprint.Lib.N27_5CarryPieces
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N22_1CurveParts

/-! Equality of two directed simple compact pieces supplies an actual
continuous increasing time correspondence. The correspondence is read
from the invariant canonical clocks, including the endpoints. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval Real Classical

namespace IGBlueprint.Lib.N27_5PieceClock
open N4_3Rep N4_5B N27_5CarryPieces

/-- For two injective raw representatives of one directed curve, the
canonical-clock conjugacy is a strictly increasing order isomorphism. -/
theorem exists_raw_clock {p q : RawCurve} (hp : Function.Injective p)
    (hq : Function.Injective q) (he : Curve.ofRaw p=Curve.ofRaw q) :
    ∃ E : unitInterval≃o unitInterval,∀ t,p t=q (E t) := by
  have hpm : StrictMono (Phi p) := (Phi_mono p).strictMono_of_injective (Phi_inj hp)
  have hqm : StrictMono (Phi q) := (Phi_mono q).strictMono_of_injective (Phi_inj hq)
  let P := hpm.orderIsoOfSurjective (Phi p) (Phi_surj p (clock_pos hp))
  let Q := hqm.orderIsoOfSurjective (Phi q) (Phi_surj q (clock_pos hq))
  let E := P.trans Q.symm
  have hE (t : unitInterval) : Phi q (E t)=Phi p t := Q.apply_symm_apply (P t)
  refine ⟨E,fun t=>?_⟩
  rw [←run_Phi hp t,he,←hE t,run_Phi hq]

/-- A continuous compact physical piece has its direct affine-time raw
representative, with no default-path ambiguity. -/
def rawPiece (a : Passage) (s t : ℝ) (hst : s≤t)
    (hc : ContinuousOn a.pos (Icc s t)) : RawCurve :=
  ⟨fun u=>pt (a.pos (s+(t-s)*u)),OnePoint.continuous_coe.comp
    (hc.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val))
      (fun u=>⟨by nlinarith [u.2.1],by nlinarith [u.2.2]⟩))⟩

theorem rawPiece_eq (a : Passage) (s t : ℝ) (hst : s≤t) (hc : ContinuousOn a.pos (Icc s t)) :
    Curve.ofRaw (rawPiece a s t hst hc)=a.piece s t :=
  (N17_2Chart.ofFun_eq fun u=>rfl).symm

theorem rawPiece_injective {a : Passage} {s t : ℝ} (hst : s<t)
    (hc : ContinuousOn a.pos (Icc s t)) (hi : InjOn a.pos (Icc s t)) :
    Function.Injective (rawPiece a s t hst.le hc) := by
  intro x y he
  have hEq := hi (show s+(t-s)*(x:ℝ)∈Icc s t from ⟨by nlinarith [x.2.1],by nlinarith [x.2.2]⟩)
    (show s+(t-s)*(y:ℝ)∈Icc s t from ⟨by nlinarith [y.2.1],by nlinarith [y.2.2]⟩)
    (OnePoint.coe_injective he)
  apply Subtype.ext
  exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel hEq)

/-- The time correspondence of two simple equal pieces maps the
original endpoints to the original endpoints. -/
theorem exists_piece_clock {a b : Passage} {s t u v : ℝ}
    (hst : s<t) (huv : u<v)
    (ha : ContinuousOn a.pos (Icc s t)) (hb : ContinuousOn b.pos (Icc u v))
    (hai : InjOn a.pos (Icc s t)) (hbi : InjOn b.pos (Icc u v))
    (he : a.piece s t=b.piece u v) :
    ∃ R : ℝ→ℝ,ContinuousOn R (Icc s t) ∧ StrictMonoOn R (Icc s t) ∧
      MapsTo R (Icc s t) (Icc u v) ∧ R s=u ∧ R t=v ∧
      ∀ r∈Icc s t,a.pos r=b.pos (R r) := by
  let P := rawPiece a s t hst.le ha
  let Q := rawPiece b u v huv.le hb
  have hEq : Curve.ofRaw P=Curve.ofRaw Q := by rw [rawPiece_eq,rawPiece_eq,he]
  obtain ⟨E,hE⟩ := exists_raw_clock (rawPiece_injective hst ha hai) (rawPiece_injective huv hb hbi) hEq
  let J (r : ℝ) := (r-s)/(t-s)
  have hJ (r : ℝ) (hr : r∈Icc s t) : J r∈unitInterval :=
    ⟨div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hst.le),
      (div_le_one (sub_pos.2 hst)).2 (sub_le_sub_right hr.2 s)⟩
  let R (r : ℝ) := u+(v-u)*(E (projIcc 0 1 zero_le_one (J r)):ℝ)
  have hRc : Continuous R := continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp (E.continuous.comp (continuous_projIcc.comp
      ((continuous_id.sub continuous_const).div_const _)))))
  have hRm : StrictMonoOn R (Icc s t) := by
    intro x hx y hy hxy
    unfold R
    apply add_lt_add_left
    apply mul_lt_mul_of_pos_left _ (sub_pos.2 huv)
    apply E.strictMono
    change (projIcc 0 1 zero_le_one (J x):ℝ)<(projIcc 0 1 zero_le_one (J y):ℝ)
    rw [projIcc_of_mem _ (hJ x hx),projIcc_of_mem _ (hJ y hy)]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hxy s) (sub_pos.2 hst)
  have hMap : MapsTo R (Icc s t) (Icc u v) := by
    intro r hr
    exact ⟨by dsimp [R];nlinarith [(E (projIcc 0 1 zero_le_one (J r))).2.1],
      by dsimp [R];nlinarith [(E (projIcc 0 1 zero_le_one (J r))).2.2]⟩
  have h0 : J s=0 := by simp [J]
  have h1 : J t=1 := div_self (sub_ne_zero.2 hst.ne')
  refine ⟨R,hRc.continuousOn,hRm,hMap,?_,?_,fun r hr=>?_⟩
  · simp [R,h0,projIcc_left,N1_2.orderIso_zero]
  · simp [R,h1,projIcc_right,N1_2.orderIso_one]
  · have hh := OnePoint.coe_injective (hE (projIcc 0 1 zero_le_one (J r)))
    change a.pos (s+(t-s)*(projIcc 0 1 zero_le_one (J r):ℝ))=b.pos (R r) at hh
    rw [projIcc_of_mem _ (hJ r hr)] at hh
    have hf : s+(t-s)*J r=r := by unfold J;field_simp [sub_ne_zero.2 hst.ne'] <;> ring
    rwa [hf] at hh

/-- Restriction of the actual directed correspondence to any smaller
nondegenerate interval gives the literal Passage.piece equality. -/
theorem piece_eq_of_clock {a b : Passage} {s t u v : ℝ}
    (hst : s<t) (ha : ContinuousOn a.pos (Icc s t)) (hb : ContinuousOn b.pos (Icc u v))
    {R : ℝ→ℝ} (hR : ContinuousOn R (Icc s t)) (hm : StrictMonoOn R (Icc s t))
    (hmap : MapsTo R (Icc s t) (Icc u v)) (he : ∀ r∈Icc s t,a.pos r=b.pos (R r))
    {r w : ℝ} (hrw : r<w) (hsub : Icc r w⊆Icc s t) :
    a.piece r w=b.piece (R r) (R w) := by
  have hRw := hm (hsub ⟨le_rfl,hrw.le⟩) (hsub ⟨hrw.le,le_rfl⟩) hrw
  have hRsub : Icc (R r) (R w)⊆Icc u v := fun x hx=>
    ⟨(hmap (hsub ⟨le_rfl,hrw.le⟩)).1.trans hx.1,hx.2.trans (hmap (hsub ⟨hrw.le,le_rfl⟩)).2⟩
  obtain ⟨E,hE⟩ := normalize_clock hrw (hR.mono hsub) (hm.mono hsub)
  let P := rawPiece a r w hrw.le (ha.mono hsub)
  let Q := rawPiece b (R r) (R w) hRw.le (hb.mono hRsub)
  have hQ : matchCost P Q=0 := N1_2.matchCost_eq_zero_of E fun x=>by
    change pt (a.pos (r+(w-r)*x))=pt (b.pos (R r+(R w-R r)*(E x:ℝ)))
    rw [←hE x]
    exact congrArg pt (he _ (hsub ⟨by nlinarith [x.2.1],by nlinarith [x.2.2]⟩))
  rw [←rawPiece_eq _ _ _ hrw.le (ha.mono hsub),←rawPiece_eq _ _ _ hRw.le (hb.mono hRsub)]
  exact Quot.sound hQ

end IGBlueprint.Lib.N27_5PieceClock

#print axioms IGBlueprint.Lib.N27_5PieceClock.exists_raw_clock
#print axioms IGBlueprint.Lib.N27_5PieceClock.rawPiece_eq
#print axioms IGBlueprint.Lib.N27_5PieceClock.rawPiece_injective
#print axioms IGBlueprint.Lib.N27_5PieceClock.exists_piece_clock
#print axioms IGBlueprint.Lib.N27_5PieceClock.piece_eq_of_clock
