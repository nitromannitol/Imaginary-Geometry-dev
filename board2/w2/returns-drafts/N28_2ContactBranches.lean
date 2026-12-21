import IGBlueprint.Lib.N28_2Flattening
import IGBlueprint.Lib.N27_2Bank

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The flattened secant argument is the actual lifted argument of
the flattened displacement, whenever the ordered arguments lie in a
simple local arc. -/
theorem flattened_argument {F : Flattening} (hF : PairLift univ F.F F.L)
    {a : Passage} {I : Set ℝ} (ha : liftedSecants I a.pos a.arg)
    {s t : ℝ} (hs : s∈I) (ht : t∈I) (hst : s<t) :
    ArgOf (F.angle a s t) (F.F (a.pos t)-F.F (a.pos s)) := by
  have hA := ha.2 (s,t) ⟨hs,ht,hst⟩
  have hne : a.pos s≠a.pos t := fun h=>hA.1 (sub_eq_zero.2 h.symm)
  have hL := (hF.2 _ (mem_univ _) _ (mem_univ _) hne).1
  have h := N27_2.arg_mul hA hL
  rw [mul_div_cancel_left₀ _ hA.1] at h
  exact h

/-- At a strictly one-sided contact, both normalized flattened branch
integers exist on full one-sided neighborhoods. -/
theorem strict_contact_branches {a b : Passage} {s t : ℝ} {e : Side}
    {F : Flattening} (hpair : a.pairedAt b s t) (hF : F.straight a s)
    (hIn : ∀ᶠ u in 𝓝[<] t,0<F.height e b u) :
    ∃ m n : ℤ,F.branches e a b s t m n := by
  obtain ⟨⟨d,hd,_,hac,hai,haA⟩,⟨c,hc,_,hbc,hbi,hbA⟩,hpos⟩ := hpair
  obtain ⟨hL,hF0,N,hN,hmono,hReal⟩ := hF
  have hsN := mem_of_mem_nhds hN
  have ht0 : F.F (b.pos t)=0 := hpos ▸ hF0
  have heOut : ∀ᶠ u in 𝓝[>] s,u∈N ∧ u∈Ioo s (s+d) :=
    (mem_nhdsWithin_of_mem_nhds hN).and (Ioo_mem_nhdsGT (lt_add_of_pos_right s hd))
  obtain ⟨r,hr,hOut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 heOut
  let A := Ioo s r
  have hsI : s∈Icc (s-d) (s+d) := ⟨by linarith,by linarith⟩
  have hAI : A⊆Icc (s-d) (s+d) := fun u hu=>⟨(by linarith [hu.1]),(hOut hu).2.2.le⟩
  have haCont : ContinuousOn (fun u=>F.angle a s u) A := by
    have h1 := haA.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun u=>(s,u)) A (secantDomain (Icc (s-d) (s+d))) from fun u hu=>⟨hsI,hAI hu,hu.1⟩)
    have h2 := hL.1.comp (continuousOn_const.prodMk (hac.mono hAI))
      (show MapsTo (fun u=>(a.pos s,a.pos u)) A {z | z.1∈(univ:Set ℂ)∧z.2∈univ∧z.1≠z.2} from
        fun u hu=>⟨mem_univ _,mem_univ _,hai.ne hsI (hAI hu) hu.1.ne⟩)
    exact h1.add h2
  have haInt (u : ℝ) (hu : u∈A) : ∃ m : ℤ,F.angle a s u=m*fullTurn := by
    have hArg := flattened_argument hL haA hsI (hAI hu) hu.1
    rw [hF0,sub_zero] at hArg
    have hpos' : 0<(F.F (a.pos u)).re := by simpa [hF0] using hmono hsN (hOut hu).1 hu.1
    have he : F.F (a.pos u)=((F.F (a.pos u)).re:ℂ) := Complex.ext rfl (by
      rw [hReal u (hOut hu).1,Complex.ofReal_im])
    have hzero : ArgOf 0 (F.F (a.pos u)) := by
      rw [he]
      exact ⟨Complex.ofReal_ne_zero.2 hpos'.ne',by simp [cis,Complex.norm_real,Real.norm_of_nonneg hpos'.le]⟩
    obtain ⟨m,hm⟩ := ArcTurn.argOf_sub hArg hzero
    exact ⟨m,by simpa using hm⟩
  obtain ⟨u,hu⟩ := nonempty_Ioo.2 hr
  obtain ⟨m,hm⟩ := haInt u hu
  have hmEq : ∀ᶠ u' in 𝓝[>] s,F.angle a s u'=fullTurn*m := by
    filter_upwards [Ioo_mem_nhdsGT hr] with u' hu'
    have he := N29_1.connected_turn_constant isPreconnected_Ioo haCont haInt hu' hu
    rw [he,hm,mul_comm]
  have heIn : ∀ᶠ u in 𝓝[<] t,0<F.height e b u ∧ u∈Ioo (t-c) t :=
    hIn.and (Ioo_mem_nhdsLT (sub_lt_self t hc))
  obtain ⟨q,hq,hIn'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 heIn
  let B := Ioo q t
  have htI : t∈Icc (t-c) (t+c) := ⟨by linarith,by linarith⟩
  have hBI : B⊆Icc (t-c) (t+c) := fun u hu=>⟨(hIn' hu).2.1.le,by linarith [hu.2]⟩
  have hbCont : ContinuousOn (fun u=>F.angle b u t) B := by
    have h1 := hbA.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun u=>(u,t)) B (secantDomain (Icc (t-c) (t+c))) from fun u hu=>⟨hBI hu,htI,hu.2⟩)
    have h2 := hL.1.comp ((hbc.mono hBI).prodMk continuousOn_const)
      (show MapsTo (fun u=>(b.pos u,b.pos t)) B {z | z.1∈(univ:Set ℂ)∧z.2∈univ∧z.1≠z.2} from
        fun u hu=>⟨mem_univ _,mem_univ _,hbi.ne (hBI hu) htI hu.2.ne⟩)
    exact h1.add h2
  have hIm (u : ℝ) (hu : u∈B) : (-F.F (b.pos u)).im≠0 := by
    have h := (hIn' hu).1
    rw [Complex.neg_im,neg_ne_zero]
    intro he
    simp [Flattening.height,he] at h
  have hargCont : ContinuousOn (fun u=>Flattening.halfArg e (-F.F (b.pos u))) B := by
    refine (Complex.continuousOn_arg.comp
      (F.F.continuous.comp_continuousOn (hbc.mono hBI)).neg
      (fun u hu=>Complex.mem_slitPlane_iff.2 (Or.inr (hIm u hu)))).congr ?_
    intro u hu
    exact N27_2.halfArg_eq e (hIm u hu)
  let D (u : ℝ) := F.angle b u t-Flattening.halfArg e (-F.F (b.pos u))
  have hdInt (u : ℝ) (hu : u∈B) : ∃ n : ℤ,D u=n*fullTurn := by
    have hArg := flattened_argument hL hbA (hBI hu) htI hu.2
    rw [ht0,zero_sub] at hArg
    have hn : -F.F (b.pos u)≠0 := fun he=>hIm u hu (by rw [he,Complex.zero_im])
    have hPrin : ArgOf (Flattening.halfArg e (-F.F (b.pos u))) (-F.F (b.pos u)) := by
      rw [N27_2.halfArg_eq e (hIm u hu)]
      exact ⟨hn,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
    exact ArcTurn.argOf_sub hArg hPrin
  obtain ⟨v,hv⟩ := nonempty_Ioo.2 hq
  obtain ⟨n,hn⟩ := hdInt v hv
  refine ⟨m,n,hmEq,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hq] with v' hv'
  have h := N29_1.connected_turn_constant isPreconnected_Ioo (hbCont.sub hargCont) hdInt hv' hv
  change D v'=D v at h
  rw [hn] at h
  dsimp [D] at h
  linarith

end IGBlueprint.Lib.N28_2
