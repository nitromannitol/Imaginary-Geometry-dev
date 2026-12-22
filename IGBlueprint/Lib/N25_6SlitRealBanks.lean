import QuantumZipper.Proofs.Complex.CaraBdry
import IGBlueprint.Lib.N25_6SimpleSlit
import IGBlueprint.Lib.N25_6PostCapArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- At an untouched real point, the full continuous inverse has
exactly the real boundary value of the locally analytic inverse. -/
theorem protected_inverse_value {E : Set ℂ} (hE : IsHPHull E) {k G : ℂ→ℂ}
    (hk : IsMapOut E k) (hG : ContinuousOn G Hbar) (hGk : ∀ z∈H\E,G (k z)=z)
    {x r : ℝ} (hr : 0<r) (hd : Disjoint (ball (x:ℂ) r) E) :
    G (reflectMapOut k (x:ℂ))=(x:ℂ) := by
  let p:=reflectMapOut k (x:ℂ)
  have hp : p.im=0:=(N4_1.reflectMapOut_protected hE hk hr hd).2.2.2.2 _
    (mem_ball_self (half_pos hr)) (by simp)
  haveI : NeBot (𝓝[QuantumZipper.H] p) := mem_closure_iff_nhdsWithin_neBot.1 (by
    show p∈closure {z:ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im];exact hp.ge)
  obtain ⟨d,hδ,V,hVd,hV0,hVe,_⟩:=protected_inverse hE hk hGk hr hd
  have hVlim : Tendsto V (𝓝[QuantumZipper.H] p) (𝓝 (x:ℂ)) := by
    rw [←hV0]
    exact (hVd.continuousOn.continuousAt (ball_mem_nhds _ hδ)).tendsto.mono_left nhdsWithin_le_nhds
  have hGlim := ((hG p hp.ge).mono QuantumZipper.H_subset_Hbar).tendsto
  refine tendsto_nhds_unique hGlim (hVlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds p hδ)] with z hz hzB
  exact hVe ⟨hzB,hz⟩

/-- Conversely, a real inverse value at a protected point has only
that single reflected preimage. -/
theorem protected_inverse_real_preimage {E : Set ℂ} (hE : IsHPHull E) {k G : ℂ→ℂ}
    (hk : IsMapOut E k) (hG : ContinuousOn G Hbar)
    (hG₁ : ∀ w∈H,G w∈H\E∧k (G w)=w)
    {x y r : ℝ} (hr : 0<r) (hd : Disjoint (ball (x:ℂ) r) E) (he : G y=x) :
    reflectMapOut k (x:ℂ)=(y:ℂ) := by
  haveI : NeBot (𝓝[H] (y:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (by show (y:ℂ)∈closure {z:ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im];simp)
  have hGlim : Tendsto G (𝓝[H] (y:ℂ)) (𝓝 (x:ℂ)) := by
    rw [←he]
    exact ((hG _ (by simp [Hbar])).mono InteractingSLE.H_subset_Hbar).tendsto
  have hkC := ((N4_1.reflectMapOut_protected hE hk hr hd).1.continuousOn.continuousAt (ball_mem_nhds _ (half_pos hr))).tendsto.comp hGlim
  have heq : (reflectMapOut k∘G)=ᶠ[𝓝[H] (y:ℂ)] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change reflectMapOut k (G z)=z
    rw [reflectMapOut_of_pos k (hG₁ z hz).1.1,(hG₁ z hz).2]
  exact tendsto_nhds_unique (hkC.congr' heq) (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- A protected real interval retains its order under the canonical
reflection. -/
theorem protected_real_ray_order {E : Set ℂ} (hE : IsHPHull E) {k : ℂ→ℂ}
    (hk : IsMapOut E k) {I : Set ℝ} (hI : Convex ℝ I)
    (hProtect : ∀ x∈I,∃ r>0,Disjoint (ball (x:ℂ) r) E) :
    StrictMonoOn (fun x:ℝ=>(reflectMapOut k x).re) I := by
  have hD (x:ℝ) (hx:x∈I) : HasDerivAt (fun y:ℝ=>(reflectMapOut k y).re)
      (deriv (reflectMapOut k) x).re x := by
    obtain ⟨r,hr,hd⟩:=hProtect x hx
    exact ((N4_1.reflectMapOut_protected hE hk hr hd).1.differentiableAt
      (ball_mem_nhds _ (half_pos hr))).hasDerivAt.real_of_complex
  apply strictMonoOn_of_deriv_pos hI (fun x hx=>(hD x hx).continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨r,hr,hd⟩:=hProtect x (interior_subset hx)
  rw [(hD x (interior_subset hx)).deriv]
  exact (N4_1.reflectMapOut_deriv_pos hE hk hr hd).1

/-- On the two untouched real rays, the inverse maps precisely the
corresponding two exterior real intervals back to those rays. The tip
therefore lies strictly between the reflected images of their bases. -/
theorem slit_real_bank_bracket {E : Set ℂ} (hE : IsHPHull E) {k G : ℂ→ℂ}
    (hk : IsMapOut E k) (hG : ContinuousOn G Hbar)
    (hG₁ : ∀ w∈H,G w∈H\E∧k (G w)=w) (hG₂ : ∀ z∈H\E,G (k z)=z)
    (hGbd : MapsTo G (Hbar\H) (frontier (H\E)))
    {l r U : ℝ} (hlr : l<r) (hU : G U∈H)
    (hProtect : ∀ x:ℝ,x≤l∨r≤x→∃ d>0,Disjoint (ball (x:ℂ) d) E)
    {R : ℝ} (hER : E⊆closedBall (0:ℂ) R) :
    let a:=(reflectMapOut k (l:ℂ)).re
    let b:=(reflectMapOut k (r:ℂ)).re
    a<U∧U<b∧
      (∀ y∈Icc a b,G y∈E ∪ (fun x:ℝ=>(x:ℂ)) '' Icc l r)∧
      (∀ y≤a,∃ x≤l,G y=(x:ℂ))∧(∀ y≥b,∃ x≥r,G y=(x:ℂ)) := by
  intro a b
  let f (x:ℝ):=(reflectMapOut k (x:ℂ)).re
  have hReal (x:ℝ) (hx:x≤l∨r≤x) : reflectMapOut k (x:ℂ)=(f x:ℂ) := by
    obtain ⟨d,hd,hD⟩:=hProtect x hx
    exact Complex.ext rfl (by simpa using (N4_1.reflectMapOut_protected hE hk hd hD).2.2.2.2 _ (mem_ball_self (half_pos hd)) (by simp))
  have hc (x:ℝ) (hx:x≤l∨r≤x) : ContinuousAt f x := by
    obtain ⟨d,hd,hD⟩:=hProtect x hx
    exact continuous_re.continuousAt.comp (((N4_1.reflectMapOut_protected hE hk hd hD).1.continuousOn.continuousAt
      (ball_mem_nhds _ (half_pos hd))).comp continuous_ofReal.continuousAt)
  have hmonoL:=protected_real_ray_order hE hk (convex_Iic l) (fun x hx=>hProtect x (Or.inl hx))
  have hmonoR:=protected_real_ray_order hE hk (convex_Ici r) (fun x hx=>hProtect x (Or.inr hx))
  obtain ⟨B,hB⟩:=ConformalImage.exists_norm_reflectMapOut_sub_le hE hk (x:=0) (by simpa using hER) zero_lt_one
  have hval (x:ℝ) (hx:x≤l∨r≤x) : G (f x)=x := by
    obtain ⟨d,hd,hD⟩:=hProtect x hx
    rw [←hReal x hx]
    exact protected_inverse_value hE hk hG hG₂ hd hD
  have hleft (y:ℝ) (hy:y≤a) : ∃ x≤l,G y=(x:ℂ) := by
    let x:=-(|B|+|l|+|y|+2)
    have hx : x<l:=by dsimp [x];linarith [neg_abs_le l,abs_nonneg B,abs_nonneg y]
    have hxB : B≤‖(x:ℂ)‖:=by rw [norm_real,Real.norm_eq_abs,abs_of_neg (by dsimp [x];linarith [abs_nonneg B,abs_nonneg l,abs_nonneg y])];dsimp [x];linarith [le_abs_self B,abs_nonneg l,abs_nonneg y]
    have hfx : f x<y:=by
      have h:=(Complex.abs_re_le_norm (reflectMapOut k (x:ℂ)-x)).trans (hB _ hxB)
      rw [sub_re,ofReal_re,abs_le] at h
      dsimp [f,x] at *
      linarith [neg_abs_le y,abs_nonneg B,abs_nonneg l]
    obtain ⟨v,hv,hfv⟩:=intermediate_value_Icc hx.le (fun z hz=>(hc z (Or.inl hz.2)).continuousWithinAt) ⟨hfx.le,hy⟩
    exact ⟨v,hv.2,by rw [←hfv];exact hval v (Or.inl hv.2)⟩
  have hright (y:ℝ) (hy:b≤y) : ∃ x≥r,G y=(x:ℂ) := by
    let x:=|B|+|r|+|y|+2
    have hx : r<x:=by dsimp [x];linarith [le_abs_self r,abs_nonneg B,abs_nonneg y]
    have hxB : B≤‖(x:ℂ)‖:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by dsimp [x];linarith [abs_nonneg B,abs_nonneg r,abs_nonneg y])];dsimp [x];linarith [le_abs_self B,abs_nonneg r,abs_nonneg y]
    have hfx : y<f x:=by
      have h:=(Complex.abs_re_le_norm (reflectMapOut k (x:ℂ)-x)).trans (hB _ hxB)
      rw [sub_re,ofReal_re,abs_le] at h
      dsimp [f,x] at *
      linarith [le_abs_self y,abs_nonneg B,abs_nonneg r]
    obtain ⟨v,hv,hfv⟩:=intermediate_value_Icc hx.le (fun z hz=>(hc z (Or.inr hz.1)).continuousWithinAt) ⟨hy,hfx.le⟩
    exact ⟨v,hv.1,by rw [←hfv];exact hval v (Or.inr hv.1)⟩
  have haU : a<U := by
    by_contra! h
    obtain ⟨x,_,he⟩:=hleft U h
    simp only [he] at hU
    exact absurd (show (0:ℝ)<((x:ℝ):ℂ).im from hU) (by simp)
  have hUb : U<b := by
    by_contra! h
    obtain ⟨x,_,he⟩:=hright U h
    simp only [he] at hU
    exact absurd (show (0:ℝ)<((x:ℝ):ℂ).im from hU) (by simp)
  refine ⟨haU,hUb,?_,hleft,hright⟩
  intro y hy
  have hfront:=hGbd (show (y:ℂ)∈QuantumZipper.Hbar\QuantumZipper.H from
    ⟨show (0:ℝ)≤(y:ℂ).im by simp,fun h=>absurd (show (0:ℝ)<(y:ℂ).im from h) (by simp)⟩)
  have hyH : G y∈Hbar := by
    rw [←InteractingSLE.closure_H]
    exact closure_mono sdiff_subset (frontier_subset_closure hfront)
  rcases (show 0≤(G y).im from hyH).eq_or_lt with h|h
  · let x:=(G y).re
    have hx : G y=(x:ℂ):=Complex.ext rfl (by simp [h.symm])
    have hxI : x∈Icc l r := by
      constructor
      · by_contra! hn
        obtain ⟨d,hd,hD⟩:=hProtect x (Or.inl hn.le)
        have he:=protected_inverse_real_preimage hE hk hG hG₁ hd hD hx
        have hlt:=hmonoL hn.le (mem_Iic.2 le_rfl) hn
        change f x<a at hlt
        rw [show f x=y from congrArg Complex.re he] at hlt
        exact (not_lt_of_ge hy.1) hlt
      · by_contra! hn
        obtain ⟨d,hd,hD⟩:=hProtect x (Or.inr hn.le)
        have he:=protected_inverse_real_preimage hE hk hG hG₁ hd hD hx
        have hlt:=hmonoR (mem_Ici.2 le_rfl) hn.le hn
        change b<f x at hlt
        rw [show f x=y from congrArg Complex.re he] at hlt
        exact (not_lt_of_ge hy.2) hlt
    exact Or.inr ⟨x,hxI,hx.symm⟩
  · apply Or.inl
    by_contra hn
    change G (y : ℂ) ∈ frontier (QuantumZipper.H \ E) at hfront
    rw [hE.isOpen.frontier_eq] at hfront
    exact hfront.2 ⟨h,hn⟩

end IGBlueprint.Lib.N25_6
