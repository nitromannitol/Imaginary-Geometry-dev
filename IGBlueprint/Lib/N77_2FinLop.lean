import IGBlueprint.Lib.N77_2FinWlk

/-! The two sides of the walk around a simple arc, and around a loop with a
tail: both follow the time of the arc, and around the loop one of them goes
once around before the tail. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- A part of a walk which follows a path with a strictly increasing clock. -/
theorem up_eq {φ k : ℝ → Sph} {G : ℝ → ℝ} {θ L α β : ℝ} (hφ : Continuous φ) (hk : ContinuousOn k (Icc α β)) (hαβ : α < β)
    (hθ : θ < L) (hG : StrictMonoOn G (Ioo θ L)) (hGI : ∀ x ∈ Ioo θ L, G x ∈ Icc α β) (h : ∀ x ∈ Ioo θ L, φ x = k (G x))
    (hL : φ L = k β) (hinf : ∀ ε > 0, ∃ x ∈ Ioo θ L, G x < α+ε) (hi : InjOn k (Ioc α β)) :
    Curve.ofFun (fun x => φ (θ+x*(L-θ))) = Curve.ofFun (fun x => k (α+(β-α)*x)) := by
  have hl : 0 < β-α := sub_pos.2 hαβ
  have hd : 0 < L-θ := sub_pos.2 hθ
  have hm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : θ+x*(L-θ) ∈ Ioo θ L := ⟨by nlinarith [hx.1],by nlinarith [hx.2]⟩
  refine N29_6Fin.curve_eq (g := fun x => (G (θ+x*(L-θ))-α)/(β-α)) (hφ.comp (by fun_prop)).continuousOn
    (hk.comp (f := fun x : ℝ => α+(β-α)*x) (by fun_prop) fun x hx => ⟨by nlinarith [hx.1],by nlinarith [hx.2]⟩)
    (fun x hx y hy hxy => (div_lt_div_iff_of_pos_right hl).2 ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ (fun ε hε => ?_)
    fun a b ha hab hb he => ?_
  · have := hG (hm x hx) (hm y hy) (by nlinarith); linarith
  · have := hGI _ (hm x hx)
    exact ⟨div_nonneg (by linarith [this.1]) hl.le,(div_le_one hl).2 (by linarith [this.2])⟩
  · rw [h _ (hm x hx),mul_div_cancel₀ _ hl.ne',add_sub_cancel]
  · simp only [one_mul,mul_one,add_sub_cancel]; exact hL
  · obtain ⟨x,hx,hlt⟩ := hinf (ε*(β-α)) (by positivity)
    refine ⟨(x-θ)/(L-θ),⟨div_pos (by linarith [hx.1]) hd,(div_lt_one hd).2 (by linarith [hx.2])⟩,?_⟩
    rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel,div_lt_iff₀ hl]
    linarith
  · have := hi (x₁ := α+(β-α)*a) (x₂ := α+(β-α)*b) ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ he
    nlinarith

/-- Near its first value an increasing continuous clock is small. -/
theorem small_of_cont {g : ℝ → ℝ} {θ L : ℝ} (hθ : θ < L) (hg : ContinuousOn g (Icc θ L)) :
    ∀ ε > 0, ∃ x ∈ Ioo θ L, g x < g θ+ε := by
  intro ε hε
  have h1 : Tendsto g (𝓝[>] θ) (𝓝 (g θ)) := by
    have := (hg θ ⟨le_rfl,hθ.le⟩).mono_left (nhdsWithin_mono θ Ioo_subset_Icc_self)
    rwa [nhdsWithin_Ioo_eq_nhdsGT hθ] at this
  have h2 : ∀ᶠ x in 𝓝[>] θ, g x < g θ+ε := h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨x,hx,hx2⟩ := (h2.and (Ioo_mem_nhdsGT hθ)).exists
  exact ⟨x,hx2,hx⟩

namespace Walk
variable {φ k : ℝ → Sph}

/-- One side of a simple arc. -/
theorem arc_up (h : Walk φ (k '' Icc 0 1)) (hk : ContinuousOn k (Icc 0 1)) (hi : InjOn k (Icc 0 1)) (h0 : φ 0 = k 1)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) (he : φ θ = k 0) :
    Curve.ofFun (fun x => φ (θ+x*(2*π-θ))) = Curve.ofFun k := by
  obtain ⟨ρ,hρc,hρ⟩ := label_cont isCompact_Icc hk continuousOn_id fun x hx y hy hxy => hi hx hy hxy
  have hv (x : ℝ) : ρ (φ x) ∈ Icc (0 : ℝ) 1 ∧ φ x = k (ρ (φ x)) := by
    obtain ⟨s,hs,hse⟩ := h.mem x
    rw [←hse,hρ s hs]; exact ⟨hs,rfl⟩
  have hgc : Continuous fun x => ρ (φ x) := hρc.comp_continuous h.cont h.mem
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have g0 : ρ (φ 0) = 1 := by rw [h0,hρ 1 hI1]; rfl
  have gθ : ρ (φ θ) = 0 := by rw [he,hρ 0 hI0]; rfl
  obtain ⟨θ₁,θ₂,p1,h12,p2,hA,hM,hZ⟩ := valley (g := fun x => ρ (φ x)) (m := 0) (M := 1) (L := 2*π) (by positivity)
    hgc.continuousOn g0 (by simp only [h.ends]; exact g0) (fun x _ => (hv x).1.1)
    (fun x hx => lt_of_le_of_ne (hv x).1.2 fun h1 => h.tip x hx (by rw [(hv x).2,h1,h0]))
    ⟨θ,⟨hθ.1.le,hθ.2.le⟩,gθ⟩ one_pos fun a b c ha hc hab hbc hpos e1 e2 => by
      have hτ := (hv a).1
      have hnot (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ ρ (φ a)) : k s ≠ k (ρ (φ a)) := fun h1 => hne (hi hs hτ h1)
      refine h.two (p := k (ρ (φ a))) (A := k '' Ico 0 (ρ (φ a))) (B := k '' Ioc (ρ (φ a)) 1)
        (isPreconnected_Ico.image _ (hk.mono fun x hx => ⟨hx.1,hx.2.le.trans hτ.2⟩))
        (isPreconnected_Ioc.image _ (hk.mono fun x hx => ⟨hτ.1.trans hx.1.le,hx.2⟩))
        (image_mono fun x hx => ⟨hx.1,hx.2.le.trans hτ.2⟩) (image_mono fun x hx => ⟨hτ.1.trans hx.1.le,hx.2⟩)
        ?_ ?_ ?_ ha hc hab hbc (hv a).2 (by rw [e1]; exact (hv b).2)
        (by rw [e1,e2]; exact (hv c).2)
      · rintro ⟨s,hs,hse⟩; exact hnot s ⟨hs.1,hs.2.le.trans hτ.2⟩ hs.2.ne hse
      · rintro ⟨s,hs,hse⟩; exact hnot s ⟨hτ.1.trans hs.1.le,hs.2⟩ hs.1.ne' hse
      · rintro _ ⟨s,hs,rfl⟩ hne
        rcases lt_trichotomy s (ρ (φ a)) with h1 | h1 | h1
        · exact Or.inl ⟨s,⟨hs.1,h1⟩,rfl⟩
        · exact (hne (by rw [h1])).elim
        · exact Or.inr ⟨s,⟨h1,hs.2⟩,rfl⟩
  have h21 : θ₁ = θ₂ := by
    refine h12.eq_of_not_lt fun hlt => h.nc _ _ hlt (k 0) fun x hx => ?_
    have h1 := hZ x ⟨hx.1.le,hx.2.le⟩
    rw [(hv x).2,h1]
  have hθ1 : θ = θ₁ := by
    have z1 := hZ θ₁ ⟨le_rfl,h12⟩
    have z2 := hZ θ₂ ⟨h12,le_rfl⟩
    rcases lt_trichotomy θ θ₁ with h1 | h1 | h1
    · have := hA ⟨hθ.1.le,h1.le⟩ ⟨p1.le,le_rfl⟩ h1
      simp only [gθ,z1,lt_self_iff_false] at this
    · exact h1
    · have := hM ⟨le_rfl,p2.le⟩ ⟨(h21 ▸ h1).le,hθ.2.le⟩ (h21 ▸ h1)
      simp only [gθ,z2,lt_self_iff_false] at this
  subst hθ1
  subst h21
  have := up_eq (G := fun x => ρ (φ x)) h.cont hk one_pos hθ.2 (hM.mono Ioo_subset_Icc_self) (fun x _ => (hv x).1)
    (fun x _ => (hv x).2) (h.ends.trans h0) (by
      have := small_of_cont hθ.2 hgc.continuousOn
      simpa only [gθ] using this) (hi.mono Ioc_subset_Icc_self)
  rw [this]
  simp only [sub_zero,one_mul,zero_add]

/-- **Both sides of a simple arc** follow the arc from its beginning. -/
theorem arc (h : Walk φ (k '' Icc 0 1)) (hk : ContinuousOn k (Icc 0 1)) (hi : InjOn k (Icc 0 1)) (h0 : φ 0 = k 1)
    (hz : ∃ x ∈ Icc 0 (2*π), φ x = k 0) : ∃ θ ∈ Ioo 0 (2*π), Curve.ofFun (fun x => φ (θ+x*(2*π-θ))) = Curve.ofFun k ∧
      Curve.ofFun (fun x => φ (θ-x*θ)) = Curve.ofFun k := by
  obtain ⟨θ,hθ,he⟩ := hz
  have hne : k 0 ≠ k 1 := fun h1 => by
    have := hi (x₁ := 0) (x₂ := 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ h1
    exact zero_ne_one this
  have hθ' : θ ∈ Ioo 0 (2*π) := ⟨lt_of_le_of_ne hθ.1 fun h1 => hne (by rw [←he,←h1,h0]),
    lt_of_le_of_ne hθ.2 fun h1 => hne (by rw [←he,h1,h.ends,h0])⟩
  refine ⟨θ,hθ',h.arc_up hk hi h0 hθ' he,?_⟩
  have h2 := h.rev.arc_up hk hi (by simp only [sub_zero]; exact h.ends.trans h0) (θ := 2*π-θ)
    (hθ := ⟨by linarith [hθ'.2],by linarith [hθ'.1]⟩) (by simpa using he)
  rw [←h2]
  congr 1
  funext x
  congr 1
  ring

/-- One side of a loop with a tail, when it goes around the loop first. -/
theorem _root_.IGBlueprint.Lib.N77_2Fin.loop_up {T g : ℝ → ℝ} {u v t θ₁ θ₂ L : ℝ} (hφ : Continuous φ)
    (hk : ContinuousOn k (Icc u t)) (huv : u < v) (hvt : v < t) (hi : InjOn k (Ioc u t)) (h12 : θ₁ < θ₂) (h2L : θ₂ < L)
    (hT : StrictMonoOn T (Ioo θ₁ θ₂)) (hTI : ∀ x ∈ Ioo θ₁ θ₂, T x ∈ Ioo u v ∧ φ x = k (T x))
    (hg : StrictMonoOn g (Icc θ₂ L)) (hgI : ∀ x ∈ Icc θ₂ L, g x ∈ Icc v t ∧ φ x = k (g x)) (he : φ θ₁ = k v)
    (hL : φ L = k t) : Curve.ofFun (fun x => φ (θ₁+x*(L-θ₁))) = Curve.ofFun (fun x => k (u+(t-u)*x)) := by
  refine up_eq (G := fun x => if x < θ₂ then T x else g x) hφ hk (huv.trans hvt) (h12.trans h2L) ?_ ?_ ?_ hL ?_ hi
  · intro x hx y hy hxy
    simp only
    split_ifs with h1 h2 h2
    · exact hT ⟨hx.1,h1⟩ ⟨hy.1,h2⟩ hxy
    · exact (hTI x ⟨hx.1,h1⟩).1.2.trans_le (hgI y ⟨not_lt.1 h2,hy.2.le⟩).1.1
    · exact (h1 (hxy.trans h2)).elim
    · exact hg ⟨not_lt.1 h1,hx.2.le⟩ ⟨not_lt.1 h2,hy.2.le⟩ hxy
  · intro x hx
    split_ifs with h1
    · have := (hTI x ⟨hx.1,h1⟩).1; exact ⟨this.1.le,(this.2.trans hvt).le⟩
    · have := (hgI x ⟨not_lt.1 h1,hx.2.le⟩).1; exact ⟨huv.le.trans this.1,this.2⟩
  · intro x hx
    split_ifs with h1
    · exact (hTI x ⟨hx.1,h1⟩).2
    · exact (hgI x ⟨not_lt.1 h1,hx.2.le⟩).2
  · intro ε hε
    by_contra! hn
    have hT1 : ∀ x ∈ Ioo θ₁ θ₂, u+ε ≤ T x := fun x hx => by
      have := hn x ⟨hx.1,hx.2.trans h2L⟩
      simpa only [hx.2,ite_true] using this
    obtain ⟨m,hm⟩ := exists_between h12
    have hK : IsClosed (k '' Icc (u+ε) (T m)) := (isCompact_Icc.image_of_continuousOn (hk.mono fun x hx =>
      ⟨by linarith [hx.1],hx.2.trans ((hTI m hm).1.2.trans hvt).le⟩)).isClosed
    have h1 : φ θ₁ ∈ k '' Icc (u+ε) (T m) := by
      refine hK.mem_of_tendsto ((hφ.tendsto θ₁).mono_left (nhdsWithin_le_nhds (s := Ioi θ₁))) ?_
      filter_upwards [Ioo_mem_nhdsGT hm.1] with x hx
      have hx' : x ∈ Ioo θ₁ θ₂ := ⟨hx.1,hx.2.trans hm.2⟩
      exact ⟨T x,⟨hT1 x hx',(hT hx' hm hx.2).le⟩,(hTI x hx').2.symm⟩
    obtain ⟨s,hs,hse⟩ := h1
    have h3 : s < v := hs.2.trans_lt (hTI m hm).1.2
    have := hi (x₁ := s) (x₂ := v) ⟨by linarith [hs.1],(h3.trans hvt).le⟩ ⟨huv,hvt.le⟩ (hse.trans he)
    exact h3.ne this

end Walk

end IGBlueprint.Lib.N77_2Fin
