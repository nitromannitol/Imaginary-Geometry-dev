import IGBlueprint.Lib.N27_5AgreesOn
import IGBlueprint.Lib.N27_5FirstCut
import IGBlueprint.Lib.N27_5LastEntry

/-! A matched compact simple piece supplies the actual local time
change and all weighted secant identities on a neighborhood of each
interior visit. The same data can be composed with a later gate chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5LocalMatch
open N27_5PieceClock N27_5AgreesOn N27_5FirstCut

/-- Local real mark agreement with a continuous increasing clock,
on a neighborhood of the specified visit. -/
def localMatch (a b : Passage) (k s t : ℝ) : Prop :=
  ∃ I : Set ℝ,I∈𝓝 s ∧ I⊆a.I ∧ ∃ R : ℝ→ℝ,
    R s=t ∧ MapsTo R I b.I ∧ StrictMonoOn R I ∧ ContinuousOn R I ∧
    (∀ x∈I,a.pos x=b.pos (R x)) ∧
    ∀ x∈I,∀ y∈I,x<y→a.offset+chi k*a.arg x y=b.offset+chi k*b.arg (R x) (R y)

/-- Extract the full local mark agreement, including an arbitrarily
small neighborhood on which the frozen eventually-pair equation
holds for every ordered pair. -/
theorem localMatch_of_agreesOn {a b : Passage} {k r S v T s : ℝ}
    (hrS : r<S) (hvT : v<T)
    (haI : Icc r S⊆a.I) (hbI : Icc v T⊆b.I)
    (ha : ContinuousOn a.pos (Icc r S)) (hb : ContinuousOn b.pos (Icc v T))
    (hai : InjOn a.pos (Icc r S)) (hbi : InjOn b.pos (Icc v T))
    (h : a.agreesOn b k r S v T) (hs : s∈Ioo r S) :
    ∃ t∈Ioo v T,localMatch a b k s t := by
  obtain ⟨R,hRc,hRm,hMap,hRr,hRS,hEq⟩ := exists_piece_clock hrS hvT ha hb hai hbi h.1
  have hs' := Ioo_subset_Icc_self hs
  have ht : R s∈Ioo v T := by
    constructor
    · rw [←hRr]
      exact hRm ⟨le_rfl,hrS.le⟩ hs' hs.1
    · rw [←hRS]
      exact hRm hs' ⟨hrS.le,le_rfl⟩ hs.2
  let F (p : ℝ×ℝ) := ((p.1,R p.1),(p.2,R p.2))
  have hRca : ContinuousAt R s := hRc.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hFc : ContinuousAt F (s,s) :=
    (continuous_fst.continuousAt.prodMk (hRca.comp continuous_fst.continuousAt)).prodMk
      (continuous_snd.continuousAt.prodMk (hRca.comp continuous_snd.continuousAt))
  have hEv := hFc.tendsto.eventually (h.2 s hs' (R s) (hMap hs') (hEq s hs'))
  obtain ⟨A,hA,B,hB,hSub⟩ := mem_nhds_prod_iff.1 hEv
  let I := A∩B∩Icc r S
  have hI : I∈𝓝 s := inter_mem (inter_mem hA hB) (Icc_mem_nhds hs.1 hs.2)
  refine ⟨R s,ht,I,hI,fun x hx=>haI hx.2,R,rfl,
    fun x hx=>hbI (hMap hx.2),hRm.mono inter_subset_right,hRc.mono inter_subset_right,
    fun x hx=>hEq x hx.2,?_⟩
  intro x hx y hy hxy
  have hPair := hSub (show (x,y)∈A×ˢB from ⟨hx.1.1,hy.1.2⟩)
  exact hPair hx.2 (hMap hx.2) hy.2 (hMap hy.2) hxy
    (hRm hx.2 hy.2 hxy) (hEq x hx.2) (hEq y hy.2)

/-- If the matched segment is interior to a genuine simple compact
arc and its earlier full history misses the interior, every
interior visit is fresh for its original entire past. -/
theorem fresh_inside_match {a : Passage} {r s T : ℝ}
    (hs : s∈Ioo r T) (hI : Icc r T⊆a.I)
    (hc : ContinuousOn a.pos (Icc r T)) (hi : InjOn a.pos (Icc r T))
    (hArc : a.localArc s) (hPrev : a.pos s∉a.earlier r) : a.fresh s := by
  have h := isolatedIn_of_cut hs hI hc hi hArc hPrev
  refine ⟨h.1,⟨h.2.1.1,le_rfl⟩,fun N hN hHit=>h.2.2 N hN ?_⟩
  apply closure_mono _ hHit
  apply image_mono
  rintro x ⟨hx,hxN⟩
  exact ⟨⟨hx.1,hx.2.trans hs.2.le⟩,hxN⟩

/-- Invert a local mark correspondence on a compact interval around
the matched visit, using its actual continuous strictly increasing
clock. The inverse retains the identical real height. -/
theorem localMatch_symm {a b : Passage} {k s t : ℝ}
    (h : localMatch a b k s t) : localMatch b a k t s := by
  obtain ⟨I,hI,hIa,R,hRs,hMap,hRm,hRc,hPos,hArg⟩ := h
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.1 hI
  let J := Icc (s-δ/2) (s+δ/2)
  have hJI : J⊆I := by
    intro x hx
    apply hSub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have hJc := hRc.mono hJI
  have hJm := hRm.mono hJI
  have hs : s∈J := ⟨by dsimp [J];linarith,by dsimp [J];linarith⟩
  have hl : s-δ/2∈J := ⟨le_rfl,by linarith⟩
  have hr : s+δ/2∈J := ⟨by linarith,le_rfl⟩
  let U := Icc (R (s-δ/2)) (R (s+δ/2))
  have he : R '' J=U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hJm.monotoneOn hl hx hx.1,hJm.monotoneOn hx hr hx.2⟩
    · intro hy
      obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc (show s-δ/2≤s+δ/2 by linarith) hJc hy
      exact ⟨x,hx,hxy⟩
  have ht : U∈𝓝 t := by
    apply Icc_mem_nhds
    · rw [←hRs]
      exact hJm hl hs (by linarith)
    · rw [←hRs]
      exact hJm hs hr (by linarith)
  let V := invFunOn R J
  have hVmap (x : ℝ) (hx : x∈U) : V x∈J := invFunOn_mem (he.symm ▸ hx)
  have hRV (x : ℝ) (hx : x∈U) : R (V x)=x := invFunOn_eq (he.symm ▸ hx)
  have hVt : V t=s := hRs ▸ hJm.injOn.leftInvOn_invFunOn hs
  have hVc : ContinuousOn V U := he ▸ N27_5LastEntry.continuousOn_time_inverse isCompact_Icc hJc hJm.injOn
  have hVm : StrictMonoOn V U := by
    intro x hx y hy hxy
    by_contra! hn
    have h := hJm.monotoneOn (hVmap y hy) (hVmap x hx) hn
    rw [hRV y hy,hRV x hx] at h
    exact hxy.not_ge h
  refine ⟨U,ht,?_,V,hVt,fun x hx=>hIa (hJI (hVmap x hx)),hVm,hVc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := he.symm ▸ hx
    exact hMap (hJI hy)
  · intro x hx
    have h := hPos (V x) (hJI (hVmap x hx))
    rw [hRV x hx] at h
    exact h.symm
  · intro x hx y hy hxy
    have h := hArg (V x) (hJI (hVmap x hx)) (V y) (hJI (hVmap y hy)) (hVm hx hy hxy)
    rw [hRV x hx,hRV y hy] at h
    exact h.symm

/-- Compose local mark correspondences in the same physical
coordinates, shrinking the source neighborhood by continuity. -/
theorem localMatch_trans {a b c : Passage} {k s t u : ℝ}
    (hab : localMatch a b k s t) (hbc : localMatch b c k t u) :
    localMatch a c k s u := by
  obtain ⟨I,hI,hIa,R,hRs,hRmap,hRm,hRc,hPos,hArg⟩ := hab
  obtain ⟨J,hJ,_,T,hTt,hTmap,hTm,hTc,hCP,hCA⟩ := hbc
  have hRj : R ⁻¹' J∈𝓝 s :=
    (hRc.continuousAt hI).preimage_mem_nhds (hRs.symm ▸ hJ)
  let L := I∩R ⁻¹' J
  refine ⟨L,inter_mem hI hRj,fun x hx=>hIa hx.1,T∘R,by simp only [Function.comp_apply,hRs,hTt],
    fun x hx=>hTmap hx.2,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hTm hx.2 hy.2 (hRm hx.1 hy.1 hxy)
  · exact hTc.comp (hRc.mono inter_subset_left) inter_subset_right
  · intro x hx
    exact (hPos x hx.1).trans (hCP _ hx.2)
  · intro x hx y hy hxy
    exact (hArg x hx.1 y hy.1 hxy).trans (hCA _ hx.2 _ hy.2 (hRm hx.1 hy.1 hxy))

/-- Compose the actual local helper clock with the gate-chart clock.
Both real weighted secant identities are retained on the same
smaller neighborhood. -/
theorem carries_of_localMatch {a b v : Passage} {k s t u : ℝ}
    {C : GateChart} (h : localMatch a b k s t) (hC : C.carries k b t v u) :
    C.carries k a s v u := by
  obtain ⟨I,hI,hIa,R,hRs,hRmap,hRm,hRc,hPos,hArg⟩ := h
  obtain ⟨hGate,J,hJ,_,T,hTt,hTmap,hTm,hTc,hCP,hCA⟩ := hC
  have hRj : R ⁻¹' J∈𝓝 s :=
    (hRc.continuousAt hI).preimage_mem_nhds (hRs.symm ▸ hJ)
  let L := I∩R ⁻¹' J
  have hL : L∈𝓝 s := inter_mem hI hRj
  refine ⟨hGate,L,hL,fun x hx=>hIa hx.1,T∘R,by simp only [Function.comp_apply,hRs,hTt],
    fun x hx=>hTmap hx.2,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hTm hx.2 hy.2 (hRm hx.1 hy.1 hxy)
  · exact hTc.comp (hRc.mono inter_subset_left) inter_subset_right
  · intro x hx
    exact ⟨(hCP _ hx.2).1,(hCP _ hx.2).2.trans (hPos _ hx.1).symm⟩
  · intro x hx y hy hxy
    exact (hArg x hx.1 y hy.1 hxy).trans (hCA _ hx.2 _ hy.2 (hRm hx.1 hy.1 hxy))

/-- A reference gate completion of two ordinary helper passages
is also the literal RealizedPair of the original marked passages
they represent near the given visits. -/
theorem realizedPair_of_helpers {O : Window} {h : Fld O} {k : ℝ}
    {T : GatePair→Set HField} {a b A B : Passage} {s t u v : ℝ}
    (ha : localMatch a A k s u) (hb : localMatch b B k t v)
    (hGate : RealizedPair k T h A B u v) : RealizedPair k T h a b s t := by
  obtain ⟨g,H',C,hg,hH,hC,hField,⟨u',hu'⟩,⟨v',hv'⟩⟩ := hGate
  exact ⟨g,H',C,hg,hH,hC,hField,⟨u',carries_of_localMatch ha hu'⟩,
    ⟨v',carries_of_localMatch hb hv'⟩⟩


end IGBlueprint.Lib.N27_5LocalMatch

#print axioms IGBlueprint.Lib.N27_5LocalMatch.localMatch_of_agreesOn
#print axioms IGBlueprint.Lib.N27_5LocalMatch.fresh_inside_match

#print axioms IGBlueprint.Lib.N27_5LocalMatch.carries_of_localMatch
#print axioms IGBlueprint.Lib.N27_5LocalMatch.realizedPair_of_helpers

#print axioms IGBlueprint.Lib.N27_5LocalMatch.localMatch_symm
#print axioms IGBlueprint.Lib.N27_5LocalMatch.localMatch_trans
