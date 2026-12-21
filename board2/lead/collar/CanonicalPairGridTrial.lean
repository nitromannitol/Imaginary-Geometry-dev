import IGBlueprint.Lib.N4_1ActualPairBoundary
import IGBlueprint.Lib.N4_1CanonicalPairField

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance Zhan.Retarget ConformalImage
namespace IGBlueprint.Lib.N4_1
set_option maxHeartbeats 1500000 in
theorem paired_bank_zero_of_inner {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {W₁ W₂ : ℝ → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hW₁0 : W₁ 0=0) (hW₂0 : W₂ 0=0)
    {s t : ℝ≥0}
    (hK₁ : fwdHull W₁ s⊆launchClosedCap N A) (hK₂ : fwdHull W₂ t⊆launchClosedCap N B)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull W₁ s ↔ localCoord B.embed z∈fwdHull W₂ t)
    {F₁ F₂ J : ℂ → ℂ} (hFe₁ : EqOn F₁ (fwdMapInv W₁ s) H) (hFe₂ : EqOn F₂ (fwdMapInv W₂ t) H)
    (hFc₁ : ContinuousOn F₁ Hbar) (hFc₂ : ContinuousOn F₂ Hbar)
    (hFlost : ∀ x : ℝ, F₁ x∉H\fwdHull W₁ s)
    {O S : Window}
    (hO : points O=H∩F₁ ⁻¹' (localCoord A.embed '' points N.outer.inside))
    (hS : points S=H∩F₁ ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hJH : MapsTo J (points O) H) (hflat : FlatAt O S J)
    (hJ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      J (fwdMap W₁ s (localCoord A.embed z))=fwdMap W₂ t (localCoord B.embed z))
    {m : ℂ → ℝ} (hMh : InnerProductSpace.HarmonicOnNhd m (points O))
    (hInner : ∀ y y' : ℝ,
      y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re →
      y'+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re →
      Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) →
      (∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O) →
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let v := i ∘ F₁
    (∀ y x : ℝ, x∈Ioo N.outer.l N.outer.r → x≠0 →
      A.wall x≠0 → B.wall x≠0 →
      (A.wall x:ℂ)∉closure (fwdHull W₁ s) → (B.wall x:ℂ)∉closure (fwdHull W₂ t) →
      Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (x:ℂ)) →
      Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall x:ℂ)) →
      Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall x:ℂ)) →
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (A.wall x∉A.word.marks → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0))) →
    ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g i v hExt x hxS
  have hF₁₀ := isConformalBijection_fwdMapInv hW₁ hW₁0 s.coe_nonneg
  have hF₁ : IsConformalBijection F₁ H (H\fwdHull W₁ s) :=
    ⟨hF₁₀.1.congr hFe₁,hF₁₀.2.congr hFe₁.symm⟩
  have hG₁ := Aux10.isConformalBijection_fwdMap hW₁ hW₁0 s.coe_nonneg
  have hG₂ := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  have hFG₁ (z : ℂ) (hz : z∈H\fwdHull W₁ s) : F₁ (fwdMap W₁ s z)=z := by
    rw [hFe₁ (hG₁.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₁ hW₁0 s.coe_nonneg hz
  have hFG₂ (z : ℂ) (hz : z∈H\fwdHull W₂ t) : F₂ (fwdMap W₂ t z)=z := by
    rw [hFe₂ (hG₂.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₂ hW₂0 t.coe_nonneg hz
  obtain ⟨ε,hε,hread⟩ := paired_bank_physical_read hn ha hb hF₁ hFc₁ hFc₂ hG₁ hFG₁ hFG₂ hfill hO hS hJH hflat hJ x hxS
  obtain ⟨r,hr,hball,-⟩ := hflat x hxS
  let ρ := min ε r
  have hρ : 0<ρ := lt_min hε hr
  have hsub : ball (x:ℂ) ρ∩H⊆points O := fun z hz => hball ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩
  let E := {z : ℝ | z∈N.outer.flat ∧ A.wall z∈A.word.marks}
  have hEf : E.Finite := by
    refine Set.Finite.of_finite_image (f:=A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨z,hz,rfl⟩; exact hz.2
    · intro y hy z hz he
      exact ha.2.2.2.2.2.2.2.2.1.injOn hy.1 hz.1 he
  let E' := (fun z : ℝ => (fwdMap W₁ s (A.wall z)).re) '' E
  have hE'f : E'.Finite := hEf.image _
  have hball' (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) : (y:ℂ)∈ball (x:ℂ) ρ := by
    rw [mem_ball,dist_eq_norm,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hcase (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) :
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (y∉E' → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) := by
    obtain ⟨hvK,hvEdge,hfa,hJreal,hgb,hvlim,hflim,hglim,hJlim⟩ :=
      hread y (ball_subset_ball (min_le_left _ _) (hball' y hy))
    have hnear : ∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hball' y hy)),self_mem_nhdsWithin] with z hz hH
      exact hsub ⟨hz,hH⟩
    by_cases hvC : v y∈closure (points N.inner.inside)
    · have hA := inner_physical_bank_interval hn ha hx hL hLi hRi hRx hlA hrA hW₁ hW₁0 hK₁ hFe₁ hFc₁ hvC hfa.symm
      let y' := (J y).re
      have hey : (y':ℂ)=J y := Complex.ext rfl (by simpa using hJreal.symm)
      have hB := inner_physical_bank_interval hn hb hx hL hLi hRi hRx hlB hrB hW₂ hW₂0 hK₂ hFe₂ hFc₂ hvC
        (by rw [hey]; exact hgb.symm)
      have hJlim' : Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) := by rw [hey]; exact hJlim
      have hlim := hInner y y' ⟨hA.1.le,hA.2.le⟩ ⟨hB.1.le,hB.2.le⟩ hJlim' hnear
      refine ⟨⟨1,?_⟩,fun _ => hlim⟩
      have h := hlim.abs
      rw [abs_zero] at h
      exact (h.eventually (Iio_mem_nhds one_pos)).mono fun _ hz => hz.le
    · obtain ⟨u,hu,hU,hu0,hfa',hgb',hclearA,hclearB,hA0,hB0⟩ :=
        exterior_physical_bank_real hn ha hb hK₁ hK₂ hvK hvEdge (by rw [hfa]; exact hFlost y) hvC
      have hvlim' : Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (u:ℂ)) := by rw [←hu]; exact hvlim
      have hflim' : Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by rw [←hfa']; exact hflim
      have hglim' : Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall u:ℂ)) := by rw [←hgb']; exact hglim
      obtain ⟨hbd,hlim⟩ := hExt y u hU hu0 hA0 hB0 hclearA hclearB hvlim' hflim' hglim'
      refine ⟨hbd,fun hyE => hlim ?_⟩
      intro hmark
      obtain ⟨w,hw⟩ := Aux10.exists_isForwardSol_of_notMem_closure hW₁ hW₁0 s.coe_nonneg hA0 hclearA
      have hF : Tendsto F₁ (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by
        refine hflim'.congr' ?_
        filter_upwards [hnear] with z hz
        have hFz : F₁ z∈f '' points N.outer.inside := (hO ▸ hz).2
        obtain ⟨p,hp,he⟩ := hFz
        have hleft := (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hp)
        change f (i (F₁ z))=F₁ z
        rw [←he]
        change f (Function.invFunOn f (closure (points N.outer.inside)) (f p))=f p
        rw [hleft]
      have h1 := (tendsto_fwdMap_of_isForwardSol_real hW₁ hW₁0 s.coe_nonneg hw).comp hF
      have h2 : Tendsto (fwdMap W₁ s ∘ F₁) (𝓝[H] (y:ℂ)) (𝓝 (y:ℂ)) := by
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        change z=fwdMap W₁ s (F₁ z)
        rw [hFe₁ hz,RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hz]
      have hycl : (y:ℂ)∈closure H := closure_H.symm ▸ mem_Hbar_of_im_eq_zero (ofReal_im y)
      haveI : NeBot (𝓝[H] (y:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hycl
      have he := tendsto_nhds_unique h1 h2
      have hval : (fwdMap W₁ s (A.wall u)).re=y := by
        rw [fwdMap_eq_of_isForwardSol hW₁ hw ⟨s.coe_nonneg,le_rfl⟩,he,ofReal_re]
      exact hyE ⟨u,⟨Ioo_subset_Icc_self hU,hmark⟩,hval⟩
  refine ⟨ρ,hρ,HarmRemovable.tendsto_zero_of_finite hE'f (hMh.mono hsub) ?_ ?_⟩
  · intro y hyE hy
    obtain ⟨C,hC⟩ := (hcase y hy).1
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.1 hC
    exact ⟨r,hr,C,hball⟩
  · intro y hy hye
    exact (hcase y hy).2 hye


theorem dense_physical_pair_bound {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {δ r₁ r₂ : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e) {ε : ℝ}
    (h₁ : ∀ k : ℕ,e k∈D → p₁ (e k)∈U → |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ k : ℕ,e k∈D → p₂ (e k)∈V → |r₂ (p₂ (e k))|≤ε) :
    ∀ z∈D, p₁ z∈U → p₂ z∈V → |δ z|≤ε+ε := by
  let O := (D∩p₁ ⁻¹' U)∩(D∩p₂ ⁻¹' V)
  have hO : IsOpen O := (hp₁.isOpen_inter_preimage hD hU).inter (hp₂.isOpen_inter_preimage hD hV)
  have hOD : O⊆D := fun _ hz => hz.1.1
  have hcl : O⊆closure (O∩range e) := he.open_subset_closure_inter hO
  have hEq : EqOn (fun z => max (|δ z|-(ε+ε)) 0) (fun _ => (0:ℝ)) (O∩range e) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have hbound : |δ (e k)|≤ε+ε := by
      rw [hcompare _ (hOD hz)]
      exact (abs_sub _ _).trans (add_le_add (h₁ k (hOD hz) hz.1.2) (h₂ k (hOD hz) hz.2.2))
    exact max_eq_right (sub_nonpos.2 hbound)
  have hc : ContinuousOn (fun z => max (|δ z|-(ε+ε)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono hOD).abs.sub continuousOn_const).prodMk continuousOn_const)
  intro z hz hzu hzv
  have h := hEq.of_subset_closure hc continuousOn_const inter_subset_left hcl ⟨⟨hz,hzu⟩,hz,hzv⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

/-- A centered harmonic difference has zero inner-bank limit if
the same dense physical tests certify small discrepancies in
shrinking strips of both actual charts. -/
theorem dense_physical_pair_limit {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ v : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {δ r₁ r₂ m : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e)
    {x : ℂ} {y y' : ℝ}
    (hv : ∀ᶠ z in 𝓝[H] x,v z∈D)
    (hm : m =ᶠ[𝓝[H] x] δ ∘ v)
    (hp₁lim : Tendsto (p₁ ∘ v) (𝓝[H] x) (𝓝[H] (y:ℂ)))
    (hp₂lim : Tendsto (p₂ ∘ v) (𝓝[H] x) (𝓝[H] (y':ℂ)))
    {a₁ b₁ a₂ b₂ : ℝ} (hy : y∈Icc a₁ b₁) (hy' : y'∈Icc a₂ b₂)
    (h₁ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₁ (e k)∈{z | a₁-η<z.re ∧ z.re<b₁+η ∧ 0<z.im ∧ z.im<η} →
      |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₂ (e k)∈{z | a₂-η<z.re ∧ z.re<b₂+η ∧ 0<z.im ∧ z.im<η} →
      |r₂ (p₂ (e k))|≤ε) :
    Tendsto m (𝓝[H] x) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η₁,hη₁,hb₁⟩ := h₁ (ε/3) (by positivity)
  obtain ⟨η₂,hη₂,hb₂⟩ := h₂ (ε/3) (by positivity)
  let U := {z : ℂ | a₁-η₁<z.re ∧ z.re<b₁+η₁ ∧ 0<z.im ∧ z.im<η₁}
  let V := {z : ℂ | a₂-η₂<z.re ∧ z.re<b₂+η₂ ∧ 0<z.im ∧ z.im<η₂}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hstrip {a b t η : ℝ} (ht : t∈Icc a b) (hη : 0<η) {g : ℂ → ℂ}
      (hg : Tendsto g (𝓝[H] x) (𝓝[H] (t:ℂ))) :
      ∀ᶠ z in 𝓝[H] x, g z∈{z | a-η<z.re ∧ z.re<b+η ∧ 0<z.im ∧ z.im<η} := by
    let O := {z : ℂ | a-η<z.re ∧ z.re<b+η ∧ z.im<η}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))
    have htO : (t:ℂ)∈O := by
      change a-η<t ∧ t<b+η ∧ (0:ℝ)<η
      exact ⟨(sub_lt_self a hη).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hη),hη⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hg).1.eventually (hO.mem_nhds htO),
      (tendsto_nhdsWithin_iff.1 hg).2] with z hz hzH
    exact ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  filter_upwards [hv,hm,hstrip hy hη₁ hp₁lim,hstrip hy' hη₂ hp₂lim] with z hz heq hzU hzV
  have hbound := dense_physical_pair_bound hD hp₁ hp₂ hU hV hδ hcompare he hb₁ hb₂ _ hz hzU hzV
  change m z=δ (v z) at heq
  rw [Real.dist_eq,sub_zero,heq]
  exact hbound.trans_lt (by linarith)


set_option maxHeartbeats 1800000 in
theorem actual_pair_mean_boundary_grid {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {δ r₁ r₂ : ℂ → ℝ} {e : ℕ → ℂ} (he : DenseRange e) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    let G₁ := fwdMap W₁ s
    let G₂ := fwdMap W₂ t
    let K₁ := fwdHull W₁ s
    let K₂ := fwdHull W₂ t
    let F := fwdMapInv W₁ s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    (K₁⊆launchClosedCap N A) → (K₂⊆launchClosedCap N B) →
    (∀ z∈closure (points N.outer.inside),f z∈K₁ ↔ g z∈K₂) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=closedLaunchMean q A a s z-closedLaunchMean q B b t z) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=r₁ (G₁ (f z))-r₂ (G₂ (g z))) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside → f (e k)∈H\K₁ →
      G₁ (f (e k))∈{z | (gmap W₁ s (A.wall L)).re-W₁ s-η<z.re ∧
        z.re<(gmap W₁ s (A.wall R)).re-W₁ s+η ∧ 0<z.im ∧ z.im<η} →
      |r₁ (G₁ (f (e k)))|≤ε) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside → g (e k)∈H\K₂ →
      G₂ (g (e k))∈{z | (gmap W₂ t (B.wall L)).re-W₂ t-η<z.re ∧
        z.re<(gmap W₂ t (B.wall R)).re-W₂ t+η ∧ 0<z.im ∧ z.im<η} →
      |r₂ (G₂ (g (e k)))|≤ε) →
    ∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto (δ ∘ i ∘ F) (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g W₁ W₂ G₁ G₂ K₁ K₂ F i S₀ hK₁ hK₂ hfill hδ hcompare hgridA hgridB
  have hW₁ : Continuous W₁ := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW₁0 : W₁ 0=0 := by simpa [W₁] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  obtain ⟨F',hF',hFG,O,S,hO,hS,hOH,hSO,hSc,hclSO,hne,hidflat,J,hJd,hJi,hJm,hJflat,hJ⟩ :=
    actual_pair_windows hn ha hb hag haw hbw ha0 hb0 hs hal hK₁ hfill
  have hFe : EqOn F' F H := by
    intro y hy
    have hFy : F y∈H\K₁ := RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hy
    have he : G₁ (F y)=y := RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hy
    exact (congrArg F' he.symm).trans (hFG _ hFy)
  have hηa : IsGeneratingTrace a.W s a.η := hal ▸ hag.1
  have hηb : IsGeneratingTrace b.W t b.η := hbl ▸ hbg.1
  obtain ⟨F₁,hFe₁,hFc₁,hFB₁,hFl₁⟩ := closed_record_inverse_extension hs haw ha0 hηa
  obtain ⟨F₂,hFe₂,hFc₂,hFB₂,hFl₂⟩ := closed_record_inverse_extension ht hbw hb0 hηb
  have hFe₁' : EqOn F₁ F H := hFe₁
  have hO' : points O=H∩F₁ ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.outer.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hS' : points S=H∩F₁ ⁻¹' (f '' points N.middle.inside) := by
    ext z
    rw [hS]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.middle.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hP : points O=H∩F ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.outer.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  have hS₀ : points S=S₀ := by
    ext z
    rw [hS']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.middle.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  let m := δ ∘ i ∘ F
  let v := i ∘ F₁
  have hMh : InnerProductSpace.HarmonicOnNhd m (points O) := by
    rw [hP]
    exact paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ
  let D := points N.outer.inside∩f ⁻¹' (H\K₁)
  let p₁ := G₁ ∘ f
  let p₂ := G₂ ∘ g
  have hfd : DifferentiableOn ℂ f (points N.outer.inside) := ha.2.2.2.2.2.2.1
  have hgd : DifferentiableOn ℂ g (points N.outer.inside) := hb.2.2.2.2.2.2.1
  have hDo : IsOpen D := hfd.continuousOn.isOpen_inter_preimage N.outer.inside.isOpen
    (isHPHull_fwdHull hW₁ s.coe_nonneg).isOpen
  have hactB (z : ℂ) (hz : z∈D) : g z∈H\K₂ :=
    ⟨(embed_pt hb hz.1).2,fun h => hz.2.2 ((hfill z (subset_closure hz.1)).2 h)⟩
  have hp₁ : ContinuousOn p₁ D := (FwdHolo.differentiableOn_fwdMap hW₁ s.coe_nonneg).continuousOn.comp
    (hfd.continuousOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hp₂ : ContinuousOn p₂ D := (FwdHolo.differentiableOn_fwdMap hW₂ t.coe_nonneg).continuousOn.comp
    (hgd.continuousOn.mono inter_subset_left) hactB
  have hδc : ContinuousOn δ D := by
    apply ((closed_launch_mean_harmonic ha q a s haw).continuousOn.sub
      ((closed_launch_mean_harmonic hb q b t hbw).continuousOn.mono
        (fun z hz => ⟨hz.1,hactB z hz⟩))).congr
    intro z hz
    exact hδ z hz.1 hz.2
  have hvread : ∀ y∈points O, v y∈D ∧ m y=δ (v y) ∧ p₁ (v y)=y ∧ p₂ (v y)=J y := by
    intro y hy
    have hyH := hOH hy
    obtain ⟨z,hz,hez⟩ := ((hP ▸ hy).2 : F y∈f '' points N.outer.inside)
    have hzi : i (F y)=z := by rw [←hez]; exact (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hz)
    have hvz : v y=z := by change i (F₁ y)=z; rw [hFe₁' hyH,hzi]
    have hfz : f z∈H\K₁ := hez.symm ▸ RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hyH
    have hGy : G₁ (f z)=y := by rw [hez]; exact RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hyH
    have hJ' : J (G₁ (f z))=G₂ (g z) := (hJ z hz hfz).2
    rw [hvz]
    exact ⟨⟨hz,hfz⟩,by change δ (i (F y))=δ z; rw [hzi],hGy,by rw [hGy] at hJ'; exact hJ'.symm⟩
  have hInner (y y' : ℝ)
      (hy : y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re)
      (hy' : y'+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re)
      (hJlim : Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)))
      (hnear : ∀ᶠ z in 𝓝[H] (y:ℂ),z∈points O) :
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
    have hread := hnear.mono fun z hz => hvread z hz
    have hvD := hread.mono fun _ h => h.1
    have hmEq := hread.mono fun _ h => h.2.1
    have h₁lim : Tendsto (p₁ ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (y:ℂ)) :=
      tendsto_id.congr' (hread.mono fun _ h => h.2.2.1.symm)
    have h₂lim : Tendsto (p₂ ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) :=
      hJlim.congr' (hread.mono fun _ h => h.2.2.2.symm)
    exact dense_physical_pair_limit hDo hp₁ hp₂ hδc (fun z hz => hcompare z hz.1 hz.2) he hvD hmEq h₁lim h₂lim
      (a₁ := (gmap W₁ s (A.wall L)).re-W₁ s) (b₁ := (gmap W₁ s (A.wall R)).re-W₁ s)
      (a₂ := (gmap W₂ t (B.wall L)).re-W₂ t) (b₂ := (gmap W₂ t (B.wall R)).re-W₂ t)
      ⟨by have h := hy.1; linarith,by have h := hy.2; linarith⟩
      ⟨by have h := hy'.1; linarith,by have h := hy'.2; linarith⟩
      (fun ε hε => by obtain ⟨η,hη,h⟩ := hgridA ε hε; exact ⟨η,hη,fun k hk hstrip => h k hk.1 hk.2 hstrip⟩)
      (fun ε hε => by obtain ⟨η,hη,h⟩ := hgridB ε hε; exact ⟨η,hη,fun k hk hstrip => h k hk.1 (hactB _ hk) hstrip⟩)
  have hJ' : ∀ z∈points N.outer.inside, f z∈H\K₁ → J (G₁ (f z))=G₂ (g z) :=
    fun z hz hz' => (hJ z hz hz').2
  have hbound := paired_bank_zero_of_inner hn ha hb hx hL hLi hRi hRx hlA hrA hlB hrB hW₁ hW₂ hW₁0 hW₂0
    hK₁ hK₂ hfill hFe₁ hFe₂ hFc₁ hFc₂ (fun x => hFl₁ x (ofReal_im x))
    hO' hS' hJm hJflat hJ' hMh hInner
  rw [←hS₀]
  refine hbound ?_
  intro y x hx' hx0 hxA hxB hclearA hclearB hv hvA hvB
  obtain ⟨⟨C,hC⟩,hlim⟩ := exterior_pair_mean_comparison ha hb hm hs ht haw hbw ha0 hb0
    haLc haRc hbLc hbRc haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx' hxA hxB hclearA hclearB hv hvA hvB
  have he : m =ᶠ[𝓝[H] (y:ℂ)] (fun z => closedLaunchMean q A a s (v z)-closedLaunchMean q B b t (v z)) := by
    filter_upwards [self_mem_nhdsWithin,(tendsto_nhdsWithin_iff.1 hv).2,
      (tendsto_nhdsWithin_iff.1 hvA).2,(tendsto_nhdsWithin_iff.1 hvA).1.eventually
        (isClosed_closure.isOpen_compl.mem_nhds hclearA)] with z hzH hzO hzA hzC
    change δ (i (F z))=_
    have hev : i (F z)=v z := by change i (F z)=i (F₁ z); rw [hFe₁' hzH]
    rw [hev]
    exact hδ _ hzO ⟨hzA,fun h => hzC (subset_closure h)⟩
  exact ⟨⟨C,by filter_upwards [hC,he] with z hz hz' ; rw [hz']; exact hz⟩,fun hx => (hlim hx).congr' he.symm⟩

open MeasureTheory ProbabilityTheory LQGMetric
open SupercriticalConformalCovariance.ZBConformal
set_option maxHeartbeats 1600000 in
theorem actual_pair_field_of_canonical_grid {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {e : ℕ → ℂ} (he : DenseRange e)
    {mref : ℂ → ℝ} {ψ φ : ℂ → ℂ} {α β : ℂ → ℝ}
    (hchart : EqOn (ψ ∘ localCoord A.embed) (φ ∘ localCoord B.embed) (points N.outer.inside))
    (hlift : EqOn (fun z => α (localCoord A.embed z)+A.arg z)
      (fun z => β (localCoord B.embed z)+B.arg z) (points N.outer.inside))
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j)) :
    let δ := fun z => canonicalLaunchDiscrepancy q A a s mref ψ α z-
      canonicalLaunchDiscrepancy q B b t mref φ β z
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    (∀ ξ : Test N.middle.inside, Integrable (fun z => δ z*ξ z)) →
    (∀ ξ : Test N.middle.inside, M₁ ξ-M₂ ξ=∫ z, δ z*ξ z) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W₁ s →
      fwdMap W₁ s (localCoord A.embed (e k))∈{z | (gmap W₁ s (A.wall L)).re-W₁ s-η<z.re ∧
        z.re<(gmap W₁ s (A.wall R)).re-W₁ s+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed (e k)))|≤ε) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord B.embed (e k)∈H\fwdHull W₂ t →
      fwdMap W₂ t (localCoord B.embed (e k))∈{z | (gmap W₂ t (B.wall L)).re-W₂ t-η<z.re ∧
        z.re<(gmap W₂ t (B.wall R)).re-W₂ t+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed (e k)))|≤ε) →
    Equivalent μ ν := by
  intro δ W₁ W₂ hInt hmean hgridA hgridB
  obtain ⟨hΓc,hΓ,htraceA,htraceB,hKA,hKB,hK₁,hK₂,hfill⟩ :=
    paired_record_hulls hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
  obtain ⟨hδ,hzero⟩ := canonical_pair_profile ha hb hchart hlift hfill
  have hcompare : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      δ z=canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed z))-
        canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed z)) := by
    intro z hz hzA
    have hzB : localCoord B.embed z∈H\fwdHull W₂ t :=
      ⟨(embed_pt hb hz).2,fun h => hzA.2 ((hfill z (subset_closure hz)).2 h)⟩
    unfold δ
    rw [canonical_centered_read haw ha0 hzA,canonical_centered_read hbw hb0 hzB]
  refine actual_pair_field_equiv hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
    p₁ p₂ hp₁ hp₂ M₁ M₂ δ C₁ C₂ hC₁ hC₂ hμ hν hInt hmean
    (fun z hz h => hzero z (middle_subset_outer hn hz) h)
    (paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ) ?_
  exact actual_pair_mean_boundary_grid hn ha hb hm hag hbg haw hbw ha0 hb0 hs ht hal hbl haLc haRc hbLc hbRc
    haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx hL hLi hRi hRx hlA hrA hlB hrB he hK₁ hK₂ hfill hδ hcompare hgridA hgridB

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.actual_pair_field_of_canonical_grid
