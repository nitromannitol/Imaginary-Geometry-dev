import IGBlueprint.Lib.N28_2CoveringDegree
import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N30_1ArcSphereChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A logarithm on the simply connected cover of the distinct-pair
configuration descends to a symmetric divided-difference argument
when its deck increment is exactly one. -/
theorem pairLift_of_unit_increment {F : ℂ→ℂ} {A : ℂ×ℂ→ℂ}
    (hA : Continuous A) (hExp : ∀ z w,cexp (A (z,w))=F (z+cexp w)-F z)
    (hStep : ∀ z w,A (z,w+deckStep)=A (z,w)+deckStep) :
    ∃ L,PairLift univ F L := by
  have hInt (k : ℤ) (z w : ℂ) : A (z,w+(k:ℂ)*deckStep)=A (z,w)+(k:ℂ)*deckStep := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k hk =>
      rw [show w+((k+1:ℤ):ℂ)*deckStep=(w+(k:ℂ)*deckStep)+deckStep by push_cast;ring,hStep,hk]
      push_cast;ring
    | pred k hk =>
      have h := hStep z (w+((k-1:ℤ):ℂ)*deckStep)
      rw [show w+((k-1:ℤ):ℂ)*deckStep+deckStep=w+(k:ℂ)*deckStep by push_cast;ring,hk] at h
      push_cast at h ⊢
      linear_combination -h
  let L (u v : ℂ) := (A (u,Complex.log (v-u))-Complex.log (v-u)).im
  have hRead (u v w : ℂ) (hn : u≠v) (hw : cexp w=v-u) :
      L u v=(A (u,w)-w).im := by
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hw.trans (Complex.exp_log (sub_ne_zero.2 hn.symm)).symm)
    have hk' : w=Complex.log (v-u)+(k:ℂ)*deckStep := by simpa [deckStep,fullTurn] using hk
    rw [hk',hInt]
    simp [L,add_sub_add_right_eq_sub]
  let S := {p : ℂ×ℂ | p.1≠p.2}
  have harg (p : ℂ×ℂ) (hp : p∈S) : ArgOf (L p.1 p.2) ((F p.2-F p.1)/(p.2-p.1)) := by
    let w := Complex.log (p.2-p.1)
    have hw : cexp w=p.2-p.1 := Complex.exp_log (sub_ne_zero.2 hp.symm)
    have he : cexp (A (p.1,w)-w)=(F p.2-F p.1)/(p.2-p.1) := by
      rw [Complex.exp_sub,hExp,hw,add_sub_cancel]
    rw [hRead _ _ w hp hw,←he]
    exact N29_1.argOf_exp_im _
  have hLc : ContinuousOn (Function.uncurry L) S := by
    intro p hp
    let d := p.2-p.1
    have hd : d≠0 := sub_ne_zero.2 hp.symm
    let w (q : ℂ×ℂ) := Complex.log ((q.2-q.1)/d)+Complex.log d
    have hwc : ContinuousAt w p := by
      apply ContinuousAt.add _ continuousAt_const
      have hslit : ((p.2-p.1)/d)∈Complex.slitPlane := by
        change d/d∈Complex.slitPlane
        rw [div_self hd]
        simp
      exact (Complex.continuousAt_clog hslit).comp ((continuous_snd.sub continuous_fst).continuousAt.div_const d)
    have hR : ContinuousAt (fun q : ℂ×ℂ=>(A (q.1,w q)-w q).im) p :=
      Complex.continuous_im.continuousAt.comp ((hA.continuousAt.comp (continuous_fst.continuousAt.prodMk hwc)).sub hwc)
    have he (q : ℂ×ℂ) (hq : q∈S) : L q.1 q.2=(A (q.1,w q)-w q).im := by
      apply hRead _ _ _ hq
      dsimp [w]
      rw [Complex.exp_add,Complex.exp_log (div_ne_zero (sub_ne_zero.2 hq.symm) hd),Complex.exp_log hd]
      field_simp
    exact hR.continuousWithinAt.congr he (he p hp)
  have hS : IsPreconnected S := by
    let q : ℂ×ℂ→ℂ×ℂ := fun p=>(p.1,p.1+cexp p.2)
    have hq : Continuous q := continuous_fst.prodMk (continuous_fst.add (Complex.continuous_exp.comp continuous_snd))
    have hRange : range q=S := by
      ext p
      constructor
      · rintro ⟨z,rfl⟩
        change z.1≠z.1+cexp z.2
        simp [Complex.exp_ne_zero]
      · intro hp
        refine ⟨(p.1,Complex.log (p.2-p.1)),?_⟩
        dsimp [q]
        rw [Complex.exp_log (sub_ne_zero.2 hp.symm),add_sub_cancel]
    rw [←hRange]
    exact isPreconnected_range hq
  have hSwap : MapsTo Prod.swap S S := fun p hp=>hp.symm
  have hSym (u v : ℂ) (hn : u≠v) : L u v=L v u := by
    let d (p : ℂ×ℂ) := L p.1 p.2-L p.2 p.1
    have hdc : ContinuousOn d S := hLc.sub (hLc.comp continuous_swap.continuousOn hSwap)
    have hdi (p : ℂ×ℂ) (hp : p∈S) : ∃ k : ℤ,d p=k*fullTurn := by
      have h := harg (p.2,p.1) hp.symm
      have he : (F p.1-F p.2)/(p.1-p.2)=(F p.2-F p.1)/(p.2-p.1) := by
        rw [←neg_sub (F p.2) (F p.1),←neg_sub p.2 p.1,neg_div_neg_eq]
      rw [he] at h
      exact ArcTurn.argOf_sub (harg p hp) h
    have h := N29_1.connected_turn_constant hS hdc hdi (show (u,v)∈S from hn) (show (v,u)∈S from hn.symm)
    dsimp [d] at h
    linarith
  refine ⟨L,?_ ,?_⟩
  · simpa only [S,mem_univ,true_and] using hLc
  · intro u _ v _ hn
    exact ⟨harg (u,v) hn,hSym u v hn⟩

/-- Any planar homeomorphism has one of its two orientations admitting
the symmetric global divided-difference lift. Postcomposing with
conjugation fixes every real value, so a directed straightening is
preserved. -/
theorem orient_homeomorph (F : ℂ ≃ₜ ℂ) :
    ∃ E : ℂ ≃ₜ ℂ, (∀ z,(F z).im=0→E z=F z) ∧ ∃ L,PairLift univ E L := by
  let M (p : ℂ×ℂ) := F (p.1+cexp p.2)-F p.1
  have hMc : Continuous M := (F.continuous.comp (continuous_fst.add (Complex.continuous_exp.comp continuous_snd))).sub
    (F.continuous.comp continuous_fst)
  have hMne : ∀ p,M p≠0 := fun p=>sub_ne_zero.2 (fun h=>Complex.exp_ne_zero p.2 (by
    have he := F.injective h;linear_combination he))
  letI : ContractibleSpace (univ:Set (ℂ×ℂ)) := convex_univ.contractibleSpace univ_nonempty
  have hsc : IsSimplyConnected (univ:Set (ℂ×ℂ)) := inferInstanceAs (SimplyConnectedSpace (univ:Set (ℂ×ℂ)))
  obtain ⟨A,hAc,hA⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hMc.continuousOn
    (by rintro ⟨p,_,hp⟩;exact hMne p hp)
  have hAc' := continuousOn_univ.1 hAc
  have hExp (z w : ℂ) : cexp (A (z,w))=F (z+cexp w)-F z := hA (mem_univ _)
  let N (w : ℂ) := F.symm (cexp w+F 0)
  have hNc : Continuous N := F.symm.continuous.comp (Complex.continuous_exp.add continuous_const)
  have hNne : ∀ w,N w≠0 := by
    intro w hw
    have he := congrArg F hw
    change F (F.symm (cexp w+F 0))=F 0 at he
    rw [F.apply_symm_apply] at he
    exact Complex.exp_ne_zero w (by linear_combination he)
  letI : ContractibleSpace (univ:Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have hsc' : IsSimplyConnected (univ:Set ℂ) := inferInstanceAs (SimplyConnectedSpace (univ:Set ℂ))
  obtain ⟨B,hBc,hB⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc' isOpen_univ hNc.continuousOn
    (by rintro ⟨w,_,hw⟩;exact hNne w hw)
  obtain ⟨d,hd,hdStep⟩ := homeo_increment_sign F (fun w=>A (0,w)) B
    (hAc'.comp (continuous_const.prodMk continuous_id)) (continuousOn_univ.1 hBc)
    (by intro w; simpa using hExp 0 w) (fun w=>hB (mem_univ w))
  obtain ⟨e,he⟩ := periodic_log_increment
    (hAc'.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) hAc'
    (fun p=>by rw [hExp,hExp,Complex.exp_add,show deckStep=(1:ℂ)*deckStep by simp,exp_deckStep 1,mul_one])
  have hed : e=d := by
    have h := (he (0,0)).symm.trans (hdStep 0)
    have hh := add_left_cancel h
    exact_mod_cast (mul_right_cancel₀ deckStep_ne hh)
  subst e
  rcases hd with rfl|hd
  · refine ⟨F,fun _ _=>rfl,pairLift_of_unit_increment hAc' hExp ?_⟩
    intro z w
    simpa using he (z,w)
  · let E := F.trans Complex.conjCLE.toHomeomorph
    let A' : ℂ×ℂ→ℂ := fun p=>conj (A p)
    have hA' : Continuous A' := Complex.continuous_conj.comp hAc'
    have hE (z w : ℂ) : cexp (A' (z,w))=E (z+cexp w)-E z := by
      change cexp (conj (A (z,w)))=conj (F (z+cexp w))-conj (F z)
      rw [Complex.exp_conj,hExp,map_sub]
    refine ⟨E,?_ ,pairLift_of_unit_increment hA' hE ?_⟩
    · intro z hz
      apply Complex.ext <;> simp [E,hz]
    · intro z w
      have h := congrArg conj (he (z,w))
      rw [hd] at h
      simpa [A',deckStep,Complex.conj_I,fullTurn] using h

end IGBlueprint.Lib.N28_2
