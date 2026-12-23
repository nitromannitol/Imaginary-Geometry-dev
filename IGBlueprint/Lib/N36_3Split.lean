import IGBlueprint.Lib.N36_3Reading
import IGBlueprint.Lib.N36_3Chain
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N36_3Count
import IGBlueprint.Lib.N36_3Dom

/-!
# Node 36.3: all arcs of one birth lie on one chord

Two arcs of one birth are nested: their probes follow one path until they are cut apart, and at
that time one of the two arcs has closed. The filling of 36.2 bounds the oscillation of all branches
at once, so the nested arcs have a limit curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

/-- The arc `b` is an initial part of the arc `b'`, with the time change between the two probes. -/
def Nest (b b' : Excursion) : Prop :=
  ∃ σ : ℝ≥0 → ℝ≥0, Continuous σ ∧ Monotone σ ∧ σ b.s = b'.s ∧ σ b.t ≤ b'.t ∧
    ∀ x ≤ b.t, pos K w h (z b'.index) (σ x) = pos K w h (z b.index) x

theorem nest_refl (b : Excursion) : Nest K w z h b b :=
  ⟨id, continuous_id, monotone_id, rfl, le_rfl, fun _ _ => rfl⟩

theorem nest_prefix (hz : inHalf z) (hr : ∀ n, RdOk K w z h n) {b b' : Excursion}
    (hb : b.s ≤ b.t) (hn : Nest K w z h b b') :
    (arcAt K w z h b).Prefix (arcAt K w z h b') := by
  obtain ⟨σ, hσc, hσm, h0, h1, he⟩ := hn
  have e := ofFun_timeChange (rd_cont K w z h hz hr b'.index) hσc.continuousOn
    (hσm.monotoneOn (Icc 0 b.t)) (f := pos K w h (z b.index)) (fun s hs => (he s hs).symm)
    hb le_rfl
  rw [h0] at e
  change (rdPc K w z h b.index b.s b.t).Prefix (rdPc K w z h b'.index b'.s b'.t)
  have e' : rdPc K w z h b'.index b'.s (σ b.t) = rdPc K w z h b.index b.s b.t := e
  rw [← e']
  exact rd_pcPrefix K w z h hz hr b'.index (h0 ▸ hσm hb) h1

/-- Two arcs of one birth are nested. -/
theorem split_nest (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
    (hQ : ∀ n m, z n ≠ z m → PairAgree K w i h (z n) (z m))
    (hS : ∀ p q (τ τ' : ℝ≥0), (∀ t < τ, rdConn K w z h p q t) → ¬ rdConn K w z h p q τ →
      rdTr K w z h q τ' = rdTr K w z h p τ → rdEnds K w i z h p τ ∨ rdEnds K w i z h q τ')
    (b b' : Excursion) (hb : occursAt K w i z h b) (hb' : occursAt K w i z h b')
    (hst : rdPc K w z h b.index 0 b.s = rdPc K w z h b'.index 0 b'.s)
    (hD : rdCmp K w z h b.index b.s (pt (z b.index)) =
      rdCmp K w z h b'.index b'.s (pt (z b'.index))) :
    Nest K w z h b b' ∨ Nest K w z h b' b := by
  obtain ⟨p, s, t⟩ := b
  obtain ⟨q, s', t'⟩ := b'
  obtain ⟨hlt, -, hmid⟩ := hb
  obtain ⟨hlt', hends', hmid'⟩ := hb'
  have hend' : rdEnds K w i z h q t' := hends'.symm.imp And.right And.right
  dsimp only at hst hD hlt hmid hlt' hmid'
  change ∀ u ∈ Ioo s t, rdMid K w i z h p u at hmid
  change ∀ u ∈ Ioo s' t', rdMid K w i z h q u at hmid'
  have hcs : rdConn K w z h p q s := by
    show pt (z q) ∈ rdCmp K w z h p s (pt (z p))
    rw [hD]
    exact mem_connectedComponentIn (rd_target K w z h hz hr q s')
  obtain ⟨τ, hsτ, hτt, hconn, hcase⟩ : ∃ τ, s < τ ∧ τ ≤ t ∧ (∀ x < τ, rdConn K w z h p q x) ∧
      (τ = t ∨ ¬ rdConn K w z h p q τ) := by
    by_cases hct : rdConn K w z h p q t
    · exact ⟨t, hlt, le_rfl, fun x hx => rd_connAnti K w z h hz hr p q hx.le hct, Or.inl rfl⟩
    set N : Set ℝ≥0 := {x | ¬ rdConn K w z h p q x} with hN
    have htN : t ∈ N := hct
    have hnot : ¬ rdConn K w z h p q (sInf N) := by
      intro hc
      obtain ⟨u, hu, hcu⟩ := rd_connOpen K w z h hz hr p q hc
      have : u ≤ sInf N := le_csInf ⟨t, htN⟩ fun x hx => by
        by_contra hxu
        exact hx (rd_connAnti K w z h hz hr p q (not_le.1 hxu).le hcu)
      exact (not_le.2 hu) this
    refine ⟨sInf N, ?_, csInf_le (OrderBot.bddBelow _) htN, fun x hx => ?_, Or.inr hnot⟩
    · by_contra hle
      exact hnot (rd_connAnti K w z h hz hr p q (not_lt.1 hle) hcs)
    · by_contra hcx
      exact (not_lt.2 (csInf_le (OrderBot.bddBelow N) (show x ∈ N from hcx))) hx
  have hSex : ∀ x, ∃ y, x < τ → rdPc K w z h q 0 y = rdPc K w z h p 0 x := by
    intro x
    by_cases hx : x < τ
    · obtain ⟨σ, h0, -, -, -, hpc, -⟩ := rd_match K w i z h hQ hz hr p q (hconn x hx)
      refine ⟨σ x, fun _ => ?_⟩
      have := hpc 0 x (show (0 : ℝ≥0) ≤ _ from bot_le) le_rfl
      rwa [h0] at this
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose S hSpc using hSex
  -- `S` is the time change of every time before `τ`
  have hSm : ∀ y < τ, S 0 = 0 ∧ (∀ a c, a ≤ c → c ≤ y → S a ≤ S c) ∧
      (∀ a c, a ≤ c → c ≤ y → ∀ v ∈ Icc (S a) (S c), ∃ u ∈ Icc a c, S u = v) ∧
      (∀ a ≤ y, pos K w h (z q) (S a) = pos K w h (z p) a) ∧
      ∀ a ≤ y, (rdEnds K w i z h p a ↔ rdEnds K w i z h q (S a)) ∧
        (rdMid K w i z h p a ↔ rdMid K w i z h q (S a)) := by
    intro y hy
    obtain ⟨σ, h0, hm, hivt, himg, hpc, hgap⟩ := rd_match K w i z h hQ hz hr p q (hconn y hy)
    have hag : ∀ a ≤ y, S a = σ a := fun a ha => by
      have h2 := hpc 0 a (show (0 : ℝ≥0) ≤ _ from bot_le) ha
      rw [h0] at h2
      exact rd_pcInj K w z h hz hr q ((hSpc a (ha.trans_lt hy)).trans h2.symm)
    refine ⟨?_, fun a c hac hc => ?_, fun a c hac hc v hv => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hag 0 (show (0 : ℝ≥0) ≤ _ from bot_le), h0]
    · rw [hag a (hac.trans hc), hag c hc]
      exact hm a c hac hc
    · rw [hag a (hac.trans hc), hag c hc] at hv
      obtain ⟨u, hu, e⟩ := hivt a c hac hc v hv
      exact ⟨u, hu, by rw [hag u (hu.2.trans hc), e]⟩
    · have h2 := himg a a le_rfl ha
      rw [Icc_self, Icc_self, image_singleton, image_singleton, singleton_eq_singleton_iff] at h2
      rw [hag a ha]
      exact h2
    · rw [hag a ha]
      exact hgap a ha
  have hτ0 : (0 : ℝ≥0) < τ := (show (0 : ℝ≥0) ≤ s from bot_le).trans_lt hsτ
  have hS0 : S 0 = 0 := (hSm 0 hτ0).1
  have hSstr : ∀ a c, a < c → c < τ → S a < S c := by
    intro a c hac hc
    refine lt_of_le_of_ne ((hSm c hc).2.1 a c hac.le le_rfl) fun e => hac.ne ?_
    exact rd_pcInj K w z h hz hr p ((hSpc a (hac.trans hc)).symm.trans (e ▸ hSpc c hc))
  have hSs : S s = s' := rd_pcInj K w z h hz hr q ((hSpc s hsτ).trans hst)
  have hbd : ∀ x < τ, S x < t' := by
    intro x hx
    by_contra hge
    rw [not_lt] at hge
    rcases le_or_gt x s with hxs | hxs
    · have := (hSm s hsτ).2.1 x s hxs le_rfl
      rw [hSs] at this
      exact (not_le.2 hlt') (hge.trans this)
    · obtain ⟨u, hu, e⟩ := (hSm x hx).2.2.1 s x hxs.le le_rfl t' (by rw [hSs]; exact ⟨hlt'.le, hge⟩)
      have hus : s < u := lt_of_le_of_ne hu.1 fun e' => by
        rw [← e', hSs] at e
        exact hlt'.ne e
      have hm := ((hSm x hx).2.2.2.2 u hu.2).2.1
        (hmid u ⟨hus, (hu.2.trans_lt hx).trans_le hτt⟩)
      rw [e] at hm
      exact rd_not_mid K w i z h hend' hm
  set τ' := sSup (S '' Iio τ) with hτ'
  have hne : (S '' Iio τ).Nonempty := ⟨S 0, mem_image_of_mem _ hτ0⟩
  have hbdd : BddAbove (S '' Iio τ) := ⟨t', by
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x hx).le⟩
  have hτ't : τ' ≤ t' := csSup_le hne (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x hx).le)
  have hStop : ∀ x < τ, S x < τ' := fun x hx => by
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    exact (hSstr x y hxy hy).trans_le (le_csSup hbdd (mem_image_of_mem _ hy))
  set g : ℝ≥0 → ℝ≥0 := fun x => if x < τ then S x else τ' with hg
  have hgS : ∀ x < τ, g x = S x := fun x hx => if_pos hx
  have hgτ : g τ = τ' := if_neg (lt_irrefl _)
  have hgstr : ∀ a c, a < c → c ≤ τ → g a < g c := by
    intro a c hac hc
    have ha := hac.trans_le hc
    rcases lt_or_eq_of_le hc with h1 | h1
    · rw [hgS a ha, hgS c h1]
      exact hSstr a c hac h1
    · rw [hgS a ha, h1, hgτ]
      exact hStop a ha
  have h0τ' : (0 : ℝ≥0) ≤ τ' := bot_le
  have hgmem : ∀ x : Icc (0 : ℝ≥0) τ, g x.1 ∈ Icc 0 τ' := fun x => by
    refine ⟨bot_le, ?_⟩
    rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · rw [hgS _ h1]
      exact (hStop _ h1).le
    · rw [h1, hgτ]
  set f : Icc (0 : ℝ≥0) τ → Icc (0 : ℝ≥0) τ' := fun x => ⟨g x.1, hgmem x⟩ with hf
  have hfm : StrictMono f := fun a c hac => hgstr a.1 c.1 hac c.2.2
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases lt_or_eq_of_le hy.2 with h1 | h1
    · obtain ⟨v, ⟨x, hx, rfl⟩, hyv⟩ := exists_lt_of_lt_csSup hne h1
      obtain ⟨u, hu, e⟩ := (hSm x hx).2.2.1 0 x bot_le le_rfl y (by
        rw [hS0]; exact ⟨bot_le, hyv.le⟩)
      have huτ : u < τ := hu.2.trans_lt hx
      refine ⟨⟨u, ⟨bot_le, huτ.le⟩⟩, Subtype.ext ?_⟩
      show g u = y
      rw [hgS u huτ, e]
    · refine ⟨⟨τ, ⟨bot_le, le_rfl⟩⟩, Subtype.ext ?_⟩
      show g τ = y
      rw [hgτ, h1]
  set e := hfm.orderIsoOfSurjective f hfs with he
  set σ : ℝ≥0 → ℝ≥0 := fun x => (e (projIcc 0 τ bot_le x)).1 with hσ
  set ρ : ℝ≥0 → ℝ≥0 := fun y => (e.symm (projIcc 0 τ' h0τ' y)).1 with hρ
  have hσc : Continuous σ :=
    continuous_subtype_val.comp (e.toHomeomorph.continuous.comp continuous_projIcc)
  have hρc : Continuous ρ :=
    continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have hσm : Monotone σ := fun a c hac => e.monotone (monotone_projIcc _ hac)
  have hρm : Monotone ρ := fun a c hac => e.symm.monotone (monotone_projIcc _ hac)
  have hσg : ∀ x ≤ τ, σ x = g x := fun x hx => by
    show (e (projIcc 0 τ bot_le x)).1 = g x
    rw [projIcc_of_mem _ (show x ∈ Icc 0 τ from ⟨bot_le, hx⟩)]
    rfl
  have hσmem : ∀ x, σ x ≤ τ' := fun x => (e (projIcc 0 τ bot_le x)).2.2
  have hρmem : ∀ y, ρ y ≤ τ := fun y => (e.symm (projIcc 0 τ' h0τ' y)).2.2
  have hρσ : ∀ x ≤ τ, ρ (σ x) = x := fun x hx => by
    show (e.symm (projIcc 0 τ' h0τ' (e (projIcc 0 τ bot_le x)).1)).1 = x
    rw [projIcc_val, e.symm_apply_apply, projIcc_of_mem _ (show x ∈ Icc 0 τ from ⟨bot_le, hx⟩)]
  have hσρ : ∀ y ≤ τ', σ (ρ y) = y := fun y hy => by
    show (e (projIcc 0 τ bot_le (e.symm (projIcc 0 τ' h0τ' y)).1)).1 = y
    rw [projIcc_val, e.apply_symm_apply, projIcc_of_mem _ (show y ∈ Icc 0 τ' from ⟨bot_le, hy⟩)]
  have hpos : ∀ x ≤ τ, pos K w h (z q) (σ x) = pos K w h (z p) x := by
    have h1 : EqOn (fun x => pos K w h (z q) (σ x)) (pos K w h (z p)) (Iio τ) := fun x hx => by
      show pos K w h (z q) (σ x) = pos K w h (z p) x
      rw [hσg x (le_of_lt hx), hgS x hx]
      exact (hSm x hx).2.2.2.1 x le_rfl
    have h2 := h1.closure ((rd_cont K w z h hz hr q).comp hσc) (rd_cont K w z h hz hr p)
    rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0, hτ0⟩)] at h2
    exact fun x hx => h2 hx
  have hσs : σ s = s' := by rw [hσg s hsτ.le, hgS s hsτ, hSs]
  have hστ : σ τ = τ' := by rw [hσg τ le_rfl, hgτ]
  have hs'τ' : s' < τ' := hSs ▸ hStop s hsτ
  have hρpos : ∀ y ≤ τ', pos K w h (z p) (ρ y) = pos K w h (z q) y := fun y hy => by
    rw [← hpos (ρ y) (hρmem y), hσρ y hy]
  have hdis : τ = t ∨ τ' = t' := by
    rcases hcase with h1 | h1
    · exact Or.inl h1
    have htr : rdTr K w z h q τ' = rdTr K w z h p τ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨ρ y, ⟨bot_le, hρmem y⟩, hρpos y hy.2⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨σ x, ⟨bot_le, hσmem x⟩, hpos x hx.2⟩
    rcases hS p q τ τ' hconn h1 htr with h2 | h2
    · refine Or.inl (le_antisymm hτt (not_lt.1 fun h3 => ?_))
      exact rd_not_mid K w i z h h2 (hmid τ ⟨hsτ, h3⟩)
    · refine Or.inr (le_antisymm hτ't (not_lt.1 fun h3 => ?_))
      exact rd_not_mid K w i z h h2 (hmid' τ' ⟨hs'τ', h3⟩)
  rcases hdis with h1 | h1
  · exact Or.inl ⟨σ, hσc, hσm, hσs, (h1 ▸ hστ : σ t = τ').le.trans hτ't, fun x hx =>
      hpos x (h1 ▸ hx)⟩
  · have hρs : ρ s' = s := by rw [← hσs, hρσ s hsτ.le]
    have hρτ : ρ t' = τ := by rw [← h1, ← hστ, hρσ τ le_rfl]
    exact Or.inr ⟨ρ, hρc, hρm, hρs, hρτ.le.trans hτt, fun y hy => hρpos y (h1 ▸ hy)⟩

/-- Oscillations of a projected branch are oscillations of the curve above it. -/
theorem osc_of_projects {F b : Curve} {U : Region} {x : Sph} (hp : F.projectsTo U x b) {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : 0 < N) (g : RawCurve) (hg : Curve.ofRaw g = b)
    (ho : OscOn g univ ε N) : OscOn F.rep univ (ε / 4) N := by
  have o1 : OscOn b.rep univ (ε / 2) N :=
    tame_matchCost (matchCost_eq_zero_of_ofRaw_eq
      ((N17_2Chart.ofRaw_rep b).trans hg.symm)) hε ho
  obtain ⟨-, hp⟩ := hp
  split_ifs at hp with hx
  · exfalso
    have hc : Curve.ofRaw (ContinuousMap.const unitInterval x) = b := by
      rw [hp]
      exact (N1_2.ofFun_eq_ofRaw (fun _ => rfl)).symm
    have o2 : OscOn (ContinuousMap.const unitInterval x) univ (ε / 4) N := by
      have := tame_matchCost (matchCost_eq_zero_of_ofRaw_eq
        (hc.trans (N17_2Chart.ofRaw_rep b).symm)) (half_pos hε) o1
      rwa [show ε / 2 / 2 = ε / 4 by ring] at this
    obtain ⟨a, c, h1, -⟩ := o2
    have h2 := (h1 ⟨0, hN⟩).2.2.2
    simp only [ContinuousMap.const_apply] at h2
    rw [CurveBorel.sdist_self] at h2
    linarith
  obtain ⟨T, hT⟩ := hp
  obtain ⟨⟨hTc, hTm, hTs⟩, -, -, hrun⟩ := hT
  set a := F.through {x} with ha
  have hsex : ∀ r : unitInterval, ∃ v ∈ unitInterval, T v = r ∧ ¬ flatInterior T v ∧
      ∀ v' ∈ unitInterval, T v' = r → v ≤ v' := by
    intro r
    set P : Set ℝ := unitInterval ∩ T ⁻¹' {(r : ℝ)} with hP
    have hPne : P.Nonempty := by
      have hr : (r : ℝ) ∈ T '' unitInterval := hTs.symm ▸ r.2
      obtain ⟨v, hv, e⟩ := hr
      exact ⟨v, hv, e⟩
    have hPc : IsClosed P := hTc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hPb : BddBelow P := ⟨0, fun v hv => hv.1.1⟩
    have hmem := hPc.csInf_mem hPne hPb
    refine ⟨sInf P, hmem.1, hmem.2, ?_, fun v' hv' e => csInf_le hPb ⟨hv', e⟩⟩
    rintro ⟨s1, hs1, u, hu, h1, h2, h3⟩
    have e1 : T s1 = T (sInf P) := le_antisymm (hTm hs1 hmem.1 h1.le)
      (h3 ▸ hTm hmem.1 hu h2.le)
    exact (not_le.2 h1) (csInf_le hPb ⟨hs1, e1.trans hmem.2⟩)
  choose v hvI hvT hvf hvmin using hsex
  have hvm : Monotone fun r => (⟨v r, hvI r⟩ : unitInterval) := by
    intro r r' hrr
    show v r ≤ v r'
    by_contra hlt
    have h1 := hTm (hvI r') (hvI r) (not_le.1 hlt).le
    rw [hvT, hvT] at h1
    have e : r = r' := le_antisymm hrr h1
    exact hlt (le_of_eq (congrArg v e))
  have o2 : OscOn a.rep univ (ε / 2) N := by
    refine oscOn_mono (f := b.rep) (g := a.rep) (φ := fun r => ⟨v r, hvI r⟩)
      (hvm.monotoneOn _) (mapsTo_univ _ _) (fun r _ r' _ h => ?_) o1
    have key : ∀ r : unitInterval, b.rep r = a.rep ⟨v r, hvI r⟩ := fun r => by
      have h2 := (hrun (v r) (hvI r)).2.1 (hvf r)
      rw [hvT] at h2
      simp only [Curve.run, dif_pos (hvI r), dif_pos r.2] at h2
      exact h2.symm
    rwa [key r, key r'] at h
  set τ := F.firstTime {x} with hτ
  have hτ01 : τ ∈ unitInterval := by
    have hb : BddBelow (insert 1 {t ∈ unitInterval | F.run t ∈ ({x} : Set Sph)}) :=
      ⟨0, by
        rintro v (rfl | hv)
        · exact zero_le_one
        · exact hv.1.1⟩
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hb (mem_insert _ _)⟩
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  have hmul : ∀ s : unitInterval, τ * (s : ℝ) ∈ unitInterval := fun s =>
    unitInterval.mul_mem hτ01 s.2
  set f1 : RawCurve := ⟨fun s => F.rep ⟨τ * s, hmul s⟩,
    F.rep.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩ with hf1
  have ha1 : a = Curve.ofRaw f1 := by
    show Curve.ofFun (fun s => F.run (0 + (τ - 0) * s)) = _
    refine N1_2.ofFun_eq_ofRaw fun s => ?_
    show F.rep ⟨τ * s, hmul s⟩ = F.run (0 + (τ - 0) * s)
    rw [zero_add, sub_zero, Curve.run, dif_pos (hmul s)]
  have o3 : OscOn f1 univ (ε / 4) N := by
    have := tame_matchCost (matchCost_eq_zero_of_ofRaw_eq
      (ha1.symm.trans (N17_2Chart.ofRaw_rep a).symm)) (half_pos hε) o2
    rwa [show ε / 2 / 2 = ε / 4 by ring] at this
  refine oscOn_mono (f := f1) (g := F.rep) (φ := fun s => ⟨τ * s, hmul s⟩) ?_ (mapsTo_univ _ _)
    (fun _ _ _ _ h => h) o3
  intro s _ s' _ hss
  exact mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ s' from hss) hτ01.1

/-- One number of oscillations bounds all branches at once. -/
theorem branch_tame (hz : inHalf z) (hr : ∀ n, RdOk K w z h n) (F : Curve)
    (hP : ∀ q, F.projectsTo half (pt (z q)) (interiorTarget K w (z q) h)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ q, ¬ OscOn (pos K w h (z q)) univ ε N := by
  obtain ⟨N, hN⟩ := tame_unit F.rep.continuous (ε / 4) (by positivity)
  have hN0 : 0 < N := by
    refine Nat.pos_of_ne_zero fun e => hN ?_
    subst e
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨N, fun q ho => hN ?_⟩
  have hu : z q ∈ H := rd_memH K w z h hz hr q
  set rr := radialTarget K w (z q) h with hrr
  set u := z q with hu'
  have htip : Continuous rr.tip := continuous_tip (hr q).1 (hr q).2.1
  have htend : Tendsto rr.tip atTop (𝓝 0) := (hr q).2.2
  set f : ℝ → Sph := fun x => if x < 1 then pt (rr.tip (x/(1-x)).toNNReal) else pt 0 with hf
  have hfc : ContinuousOn f unitInterval := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with h1 | h1
    · have e : f =ᶠ[𝓝 x] fun y => pt (rr.tip (y/(1-y)).toNNReal) := by
        filter_upwards [Iio_mem_nhds h1] with y hy
        exact if_pos hy
      refine (ContinuousAt.congr ?_ e.symm).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp (htip.continuousAt.comp
        (continuous_real_toNNReal.continuousAt.comp
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
            (sub_ne_zero.2 (Ne.symm h1.ne)))))
    · subst h1
      have hlt : ContinuousWithinAt f (Iio 1) 1 := by
        have h2 : Tendsto (fun y : ℝ => pt (rr.tip (y/(1-y)).toNNReal)) (𝓝[<] 1) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (htend.comp N1_2.tendsto_clock)
        have h3 : f 1 = pt 0 := if_neg (lt_irrefl _)
        unfold ContinuousWithinAt
        rw [h3]
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (if_pos hy).symm
      exact (continuousWithinAt_Iio_iff_Iic.1 hlt).mono fun y hy => hy.2
  have hgc : Continuous (diskToHalf u) := N59_2.diskToHalf_continuous hu
  have hint : interiorTarget K w u h = Curve.ofFun (diskToHalf u ∘ f) := by
    show (Curve.ofFun f).map (diskToHalf u) = _
    exact N27_5.map_ofFun_on hfc isCompact_univ hgc.continuousOn (mapsTo_univ _ _)
  set g : RawCurve := ⟨fun x => diskToHalf u (f x),
    hgc.comp (continuousOn_iff_continuous_restrict.1 hfc)⟩ with hg
  have hgb : Curve.ofRaw g = interiorTarget K w u h := by
    rw [hint]
    exact (N1_2.ofFun_eq_ofRaw (q := g) (fun _ => rfl)).symm
  have hcl : ∀ y : ℝ≥0, (y : ℝ) / (1 + y) ∈ unitInterval := fun y => by
    have h1 : (0 : ℝ) < 1 + y := by positivity
    exact ⟨div_nonneg y.2 h1.le, (div_le_one h1).2 (by linarith)⟩
  refine osc_of_projects (hP q) hε hN0 g hgb ?_
  refine oscOn_mono (f := pos K w h u) (g := g) (φ := fun y => ⟨(y : ℝ) / (1 + y), hcl y⟩)
    ?_ (mapsTo_univ _ _) (fun a _ c _ hac => ?_) ho
  · intro a _ c _ hac
    show (a : ℝ) / (1 + a) ≤ (c : ℝ) / (1 + c)
    have ha : (0 : ℝ) < 1 + a := by positivity
    have hc : (0 : ℝ) < 1 + c := by positivity
    rw [div_le_div_iff₀ ha hc]
    have : (a : ℝ) ≤ c := hac
    nlinarith
  · have key : ∀ y : ℝ≥0, g ⟨(y : ℝ) / (1 + y), hcl y⟩ = pos K w h u y := fun y => by
      have h1 : (0 : ℝ) < 1 + y := by positivity
      have h2 : (y : ℝ) / (1 + y) < 1 := (div_lt_one h1).2 (by linarith)
      have h3 : ((y : ℝ) / (1 + y)) / (1 - (y : ℝ) / (1 + y)) = y := by
        field_simp
        ring
      show diskToHalf u (f ((y : ℝ) / (1 + y))) = diskToHalf u (pt (rr.tip y))
      rw [hf]
      simp only [if_pos h2, h3, Real.toNNReal_coe]
    rwa [key a, key c]

/-- All arcs of one birth lie on one chord. -/
theorem commonChord_of_split (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
    (hQ : ∀ n m, z n ≠ z m → PairAgree K w i h (z n) (z m))
    (hS : ∀ p q (τ τ' : ℝ≥0), (∀ t < τ, rdConn K w z h p q t) → ¬ rdConn K w z h p q τ →
      rdTr K w z h q τ' = rdTr K w z h p τ → rdEnds K w i z h p τ ∨ rdEnds K w i z h q τ')
    (F : Curve) (hP : ∀ q, F.projectsTo half (pt (z q)) (interiorTarget K w (z q) h)) :
    CommonChord K w i z h := by
  intro a ha
  have hr' : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid :=
    fun q => ⟨(hr q).1, (hr q).2.1⟩
  set B : Set Excursion := {b | occursAt K w i z h b ∧ sameBirthAt K w z h a b} with hB
  have hnt := arc_nontrivial K w z h a hz (hr' a.index) ha.1
  have href : (arcAt K w z h a).Prefix (arcAt K w z h a) :=
    nest_prefix K w z h hz hr ha.1.le (nest_refl K w z h a)
  have haB : a ∈ B := ⟨ha, rfl, _, hnt, href, href⟩
  have hBc : B.Countable := by
    have hq : ∀ b : B, ∃ r : ℚ, (b.1.s : ℝ) < r ∧ (r : ℝ) < b.1.t := fun b =>
      exists_rat_btwn (NNReal.coe_lt_coe.2 b.2.1.1)
    choose r hr1 hr2 using hq
    have hinj : Function.Injective fun b : B => (b.1.index, r b) := by
      rintro ⟨⟨n, s, t⟩, hb⟩ ⟨⟨m, s', t'⟩, hb'⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      dsimp only at e1
      subst e1
      have h1 := hr1 ⟨_, hb⟩
      have h2 := hr2 ⟨_, hb⟩
      have h3 := hr1 ⟨_, hb'⟩
      have h4 := hr2 ⟨_, hb'⟩
      rw [e2] at h1 h2
      dsimp only at h1 h2 h3 h4
      have hex : excur (radialTarget K w (z n) h) i s t := ⟨hb.1.1,
        hb.1.2.1.imp And.left And.left, hb.1.2.1.symm.imp And.right And.right, hb.1.2.2⟩
      have hex' : excur (radialTarget K w (z n) h) i s' t' := ⟨hb'.1.1,
        hb'.1.2.1.imp And.left And.left, hb'.1.2.1.symm.imp And.right And.right, hb'.1.2.2⟩
      have hs : s = s' := by
        by_contra hne
        have hd := excur_disjoint i _ s t s' t' hex hex' hne
        set x : ℝ≥0 := Real.toNNReal (r ⟨_, hb'⟩ : ℝ) with hx
        have h0 : (0 : ℝ) ≤ (r ⟨_, hb'⟩ : ℝ) := s.2.trans h1.le
        have hxv : (x : ℝ) = (r ⟨_, hb'⟩ : ℝ) := Real.coe_toNNReal _ h0
        refine Set.disjoint_left.1 hd (show x ∈ Ioo s t from ⟨?_, ?_⟩)
          (show x ∈ Ioo s' t' from ⟨?_, ?_⟩) <;>
          rw [← NNReal.coe_lt_coe, hxv] <;> assumption
      subst hs
      have ht : t = t' := by
        have key : ∀ t t' : ℝ≥0, excur (radialTarget K w (z n) h) i s t →
            excur (radialTarget K w (z n) h) i s t' → ¬ t < t' := by
          intro t t' ha ha' hlt
          have hm := ha'.2.2.2 t ⟨ha.1, hlt⟩
          rcases ha.2.2.1 with e | e
          · exact hm.1.ne' e
          · exact hm.2.ne e
        exact le_antisymm (not_lt.1 (key t' t hex' hex)) (not_lt.1 (key t t' hex hex'))
      subst ht
      rfl
    have : Countable B := hinj.countable
    exact Set.countable_coe_iff.1 this
  obtain ⟨en, hen⟩ := hBc.exists_eq_range ⟨a, haB⟩
  have henB : ∀ n, en n ∈ B := fun n => hen ▸ mem_range_self n
  have hnest : ∀ b ∈ B, ∀ b' ∈ B, Nest K w z h b b' ∨ Nest K w z h b' b := by
    intro b hb b' hb'
    have hst : ∀ c ∈ B, rdPc K w z h c.index 0 c.s = rdPc K w z h a.index 0 a.s := fun c hc =>
      hc.2.1.symm
    have hD : ∀ c ∈ B, rdCmp K w z h c.index c.s (pt (z c.index)) = birthDom K w z h a :=
      fun c hc => by
        rw [birthDom_eq K w z h hz hr' a c ha.1 hc.1.1.le hc.2]
        exact (rd_birthDom K w z h hz hr c.index c.s c.t).symm
    exact split_nest K w i z h hz hr hQ hS b b' hb.1 hb'.1 ((hst b hb).trans (hst b' hb').symm)
      ((hD b hb).trans (hD b' hb').symm)
  let f : ℕ → Excursion := fun n => Nat.rec (en 0)
    (fun n c => if Nest K w z h c (en (n+1)) then en (n+1) else c) n
  have hf1 : ∀ n, f (n+1) =
      if Nest K w z h (f n) (en (n+1)) then en (n+1) else f n := fun n => rfl
  have hfB : ∀ n, f n ∈ B := by
    intro n
    induction n with
    | zero => exact henB 0
    | succ n ih =>
      rw [hf1]
      split_ifs
      exacts [henB _, ih]
  have hstep : ∀ n, Nest K w z h (f n) (f (n+1)) := fun n => by
    rw [hf1]
    split_ifs with hc
    exacts [hc, nest_refl K w z h _]
  have hcover : ∀ n, Nest K w z h (en n) (f n) := by
    intro n
    cases n with
    | zero => exact nest_refl K w z h _
    | succ n =>
      rw [hf1]
      split_ifs with hc
      · exact nest_refl K w z h _
      · exact (hnest _ (hfB n) _ (henB (n+1))).resolve_left hc
  choose σ hσc hσm hσ0 hσ1 hσe using hstep
  have hst : ∀ n, (f n).s ≤ (f n).t := fun n => (hfB n).1.1.le
  obtain ⟨c, hc⟩ := chain_curve (fun n => pos K w h (z (f n).index))
    (fun n => rd_cont K w z h hz hr _) (fun n => (f n).s) (fun n => (f n).t) σ hst
    (fun n => (hσc n).continuousOn) (fun n => (hσm n).monotoneOn _) hσ0 hσ1
    (fun n x hx => hσe n x hx.2) (fun ε hε => by
      obtain ⟨N, hN⟩ := branch_tame K w z h hz hr F hP ε hε
      exact ⟨N, fun n ho => hN (f n).index (oscOn_mono (φ := id) (monotone_id.monotoneOn _)
        (mapsTo_univ _ _) (fun _ _ _ _ h => h) ho)⟩)
  refine ⟨c, fun b hb hs => ?_⟩
  obtain ⟨n, rfl⟩ : b ∈ range en := hen ▸ ⟨hb, hs⟩
  exact rd_prefixTrans (nest_prefix K w z h hz hr (henB n).1.1.le (hcover n)) (hc n)

end IGBlueprint.Lib.N36_3
