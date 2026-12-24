import IGBlueprint.Lib.N79_1DlpTrn

/-!
# Node 79.1, change of coordinates in a pocket: the inverse of the reading map up to the inner edge

`Rdg`: what is used of the reading map `f` of a grown strip and of its extension `fc` to the closed strip; `Z` is the line with its translates.
`inverse`: a conformal chart `ψ` of the half disc which stays off `Z` and takes the diameter into `Z` and the old edge factors through `fc`, with a
factor `θ` which is continuous up to the diameter and takes it to the inner edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint

/-- A reading map in plane coordinates. -/
structure Rdg (m M : ℝ) (f fc : ℂ → ℂ) (Z : Set ℂ) : Prop where
  pos : 0 < m
  diff : DifferentiableOn ℂ f (Sr m)
  inj : InjOn f (Sr m)
  maps : MapsTo f (Sr m) (Sr M)
  cont : ContinuousOn fc {w | w.re ∈ Icc 0 m}
  eq : EqOn fc f (Sr m)
  edge : ∀ w : ℂ, w.re ∈ Icc 0 m → (w.re = m ↔ (fc w).re = M)
  near : ∃ B : ℝ, ∀ w : ℂ, w.re ∈ Icc 0 m → |(fc w).im - w.im| ≤ B
  off : ∀ w ∈ Sr m, f w ∉ Z
  onb : ∀ w : ℂ, w.re = 0 → (fc w).re = 0 ∨ fc w ∈ Z
  nst : ∀ y y' : ℝ, y < y' → ∃ s ∈ Icc y y', fc (s * Complex.I) ≠ fc (y * Complex.I)

variable {m M : ℝ} {f fc : ℂ → ℂ} {Z : Set ℂ}

theorem isCompact_box (m a b : ℝ) : IsCompact {w : ℂ | w.re ∈ Icc 0 m ∧ w.im ∈ Icc a b} := by
  have e : {w : ℂ | w.re ∈ Icc 0 m ∧ w.im ∈ Icc a b} = Icc 0 m ×ℂ Icc a b := by ext w; simp [Complex.mem_reProdIm]
  rw [e]; exact isCompact_Icc.reProdIm isCompact_Icc

theorem isClosed_strip (m : ℝ) : IsClosed {w : ℂ | w.re ∈ Icc 0 m} := isClosed_Icc.preimage Complex.continuous_re

theorem Sr_sub (m : ℝ) : Sr m ⊆ {w : ℂ | w.re ∈ Icc 0 m} := fun _ h => ⟨h.1.le, h.2.le⟩

theorem isOpen_image (h : Rdg m M f fc Z) : IsOpen (f '' Sr m) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := h.diff.analyticAt ((isOpen_Sr m).mem_nhds hz)
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_Sr m) h.diff h.inj hz)]
  exact image_mem_map ((isOpen_Sr m).mem_nhds hz)

/-- A limit of values of the reading map is a value of the extension. -/
theorem closed_image (h : Rdg m M f fc Z) {z : ℂ} (hz : z ∈ closure (f '' Sr m)) : ∃ w : ℂ, w.re ∈ Icc 0 m ∧ fc w = z := by
  obtain ⟨B, hB⟩ := h.near
  set K : Set ℂ := {w : ℂ | w.re ∈ Icc 0 m ∧ w.im ∈ Icc (z.im - 1 - B) (z.im + 1 + B)} with hK
  have hKc : IsCompact (fc '' K) := (isCompact_box _ _ _).image_of_continuousOn (h.cont.mono fun w hw => hw.1)
  have h1 : z ∈ closure (fc '' K) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hz (min ε 1) (lt_min hε one_pos)
    refine ⟨f w, ⟨w, ⟨Sr_sub m hw, ?_⟩, h.eq hw⟩, hd.trans_le (min_le_left _ _)⟩
    have h2 := hB w (Sr_sub m hw)
    rw [h.eq hw] at h2
    have h3 : |z.im - (f w).im| < 1 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hd.trans_le (min_le_right _ _))
    rw [abs_le] at h2; rw [abs_lt] at h3
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  rw [hKc.isClosed.closure_eq] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨w, hw.1, e⟩

/-- A connected set of the strip off the line which meets the image lies in the image. -/
theorem sub_image (h : Rdg m M f fc Z) {S : Set ℂ} (hS : IsPreconnected S) (h1 : ∀ z ∈ S, z ∈ Sr M ∧ z ∉ Z)
    (h2 : (S ∩ f '' Sr m).Nonempty) : S ⊆ f '' Sr m := by
  refine hS.subset_of_closure_inter_subset (isOpen_image h) h2 ?_
  rintro z ⟨hz, hzS⟩
  obtain ⟨w, hw, rfl⟩ := closed_image h hz
  obtain ⟨a1, a2⟩ := h1 _ hzS
  have hwm : w.re ≠ m := fun e => a1.2.ne ((h.edge w hw).1 e)
  have hw0 : w.re ≠ 0 := fun e => (h.onb w e).elim a1.1.ne' a2
  have hwS : w ∈ Sr m := ⟨lt_of_le_of_ne hw.1 hw0.symm, lt_of_le_of_ne hw.2 hwm⟩
  exact ⟨w, hwS, (h.eq hwS).symm⟩

/-- **The inverse of the reading map in a chart**, up to the inner edge. -/
theorem inverse (h : Rdg m M f fc Z) {δ : ℝ} {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (QuantumZipper.Hbar ∩ ball (0:ℂ) δ))
    (hd : DifferentiableOn ℂ ψ (halfDisk δ)) (hi : InjOn ψ (halfDisk δ)) (h1 : ∀ ζ ∈ halfDisk δ, ψ ζ ∈ Sr M ∧ ψ ζ ∉ Z)
    (h2 : ∀ ζ ∈ ball (0:ℂ) δ, ζ.im = 0 → ((ψ ζ).re = 0 ∨ ψ ζ ∈ Z) ∧ (ψ ζ).re < M) (h3 : ∃ ζ ∈ halfDisk δ, ψ ζ ∈ f '' Sr m) :
    ∃ θ : ℂ → ℂ, ContinuousOn θ (QuantumZipper.Hbar ∩ ball (0:ℂ) δ) ∧ DifferentiableOn ℂ θ (halfDisk δ) ∧ InjOn θ (halfDisk δ) ∧
      MapsTo θ (halfDisk δ) (Sr m) ∧ (∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, fc (θ ζ) = ψ ζ) ∧
      ∀ ζ ∈ ball (0:ℂ) δ, ζ.im = 0 → (θ ζ).re = 0 := by
  have hDconv : Convex ℝ (halfDisk δ) := by
    have e : halfDisk δ = {z : ℂ | 0 < z.im} ∩ ball (0:ℂ) δ := rfl
    rw [e]; exact ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm).inter (convex_ball _ _)
  have hDsub : halfDisk δ ⊆ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hDo : IsOpen (halfDisk δ) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hin : ψ '' halfDisk δ ⊆ f '' Sr m := by
    obtain ⟨ζ, hζ, hζ'⟩ := h3
    refine sub_image h (hDconv.isPreconnected.image _ hd.continuousOn) ?_ ⟨ψ ζ, ⟨ζ, hζ, rfl⟩, hζ'⟩
    rintro _ ⟨z, hz, rfl⟩; exact h1 z hz
  -- the inverse inside
  set g := Function.invFunOn f (Sr m) with hg
  have gspec : ∀ ζ ∈ halfDisk δ, g (ψ ζ) ∈ Sr m ∧ f (g (ψ ζ)) = ψ ζ := fun ζ hζ => by
    obtain ⟨w, hw, e⟩ := hin ⟨ζ, hζ, rfl⟩
    exact ⟨Function.invFunOn_mem ⟨w, hw, e⟩, Function.invFunOn_eq ⟨w, hw, e⟩⟩
  have hgd : DifferentiableOn ℂ g (f '' Sr m) := by
    rintro _ ⟨z, hz, rfl⟩
    have hgf : ∀ x ∈ Sr m, g (f x) = x := fun x hx => h.inj.leftInvOn_invFunOn hx
    have hcz : ContinuousAt g (f z) := by
      rw [ContinuousAt, hgf z hz]
      intro N hN
      rw [mem_map]
      have han := h.diff.analyticAt ((isOpen_Sr m).mem_nhds hz)
      have hmap := han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_Sr m) h.diff h.inj hz)
      have : f '' (N ∩ Sr m) ∈ 𝓝 (f z) := by
        rw [← hmap]; exact image_mem_map (inter_mem hN ((isOpen_Sr m).mem_nhds hz))
      refine mem_of_superset this ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, hgf x hx.2]; exact hx.1
    have hder : HasDerivAt f (deriv f z) (g (f z)) := by
      rw [hgf z hz]; exact (h.diff.differentiableAt ((isOpen_Sr m).mem_nhds hz)).hasDerivAt
    have hev : ∀ᶠ y in 𝓝 (f z), f (g y) = y := by
      filter_upwards [(isOpen_image h).mem_nhds ⟨z, hz, rfl⟩] with y hy using Function.invFunOn_eq hy
    exact (HasDerivAt.of_local_left_inverse hcz hder
      (QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_Sr m) h.diff h.inj hz) hev).differentiableAt.differentiableWithinAt
  set θ₀ : ℂ → ℂ := g ∘ ψ with hθ₀
  have θd : DifferentiableOn ℂ θ₀ (halfDisk δ) := hgd.comp hd fun z hz => hin ⟨z, hz, rfl⟩
  obtain ⟨B, hB⟩ := h.near
  -- limits at the diameter
  have lim : ∀ x ∈ ball (0:ℂ) δ, x.im = 0 → ∃ y : ℝ, fc (y * Complex.I) = ψ x ∧ Tendsto θ₀ (𝓝[halfDisk δ] x) (𝓝 (y * Complex.I)) := by
    intro x hx hx0
    have hxcl : x ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨hx0.ge, hx⟩
    have hψx : Tendsto ψ (𝓝[halfDisk δ] x) (𝓝 (ψ x)) := (hc x hxcl).mono_left (nhdsWithin_mono _ hDsub)
    have nb : (𝓝[halfDisk δ] x).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
      have hr : 0 < δ - ‖x‖ := by have := mem_ball_zero_iff.1 hx; linarith
      set t : ℝ := min (ε/2) ((δ - ‖x‖)/2) with ht
      have t0 : 0 < t := lt_min (by linarith) (by linarith)
      have n1 : ‖(t:ℂ) * Complex.I‖ = t := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg t0.le]
      refine ⟨x + t * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · show 0 < (x + t * Complex.I).im
        simpa [hx0] using t0
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [n1]; linarith [min_le_right (ε/2) ((δ - ‖x‖)/2)]
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, n1]; linarith [min_le_left (ε/2) ((δ - ‖x‖)/2)]
    set F := map θ₀ (𝓝[halfDisk δ] x) with hF
    set K : Set ℂ := {w : ℂ | w.re ∈ Icc 0 m ∧ w.im ∈ Icc ((ψ x).im - 1 - B) ((ψ x).im + 1 + B)} with hK
    have hKF : K ∈ F := by
      have e1 : ∀ᶠ ζ in 𝓝[halfDisk δ] x, dist (ψ ζ) (ψ x) < 1 := hψx.eventually (ball_mem_nhds _ one_pos)
      show ∀ᶠ ζ in 𝓝[halfDisk δ] x, θ₀ ζ ∈ K
      filter_upwards [e1, self_mem_nhdsWithin] with ζ d1 hζ
      obtain ⟨g1, g2⟩ := gspec ζ hζ
      refine ⟨Sr_sub m g1, ?_⟩
      have n1 := hB _ (Sr_sub m g1)
      rw [h.eq g1, g2] at n1
      have n2 : |(ψ ζ).im - (ψ x).im| < 1 := by
        rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
      show (g (ψ ζ)).im ∈ _
      rw [abs_le] at n1; rw [abs_lt] at n2
      constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
    have hψF : Tendsto fc F (𝓝 (ψ x)) := by
      rw [hF, tendsto_map'_iff]
      refine hψx.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      obtain ⟨g1, g2⟩ := gspec ζ hζ
      exact ((h.eq g1).trans g2).symm
    -- cluster points
    have clus : ∀ w, ClusterPt w F → w.re = 0 ∧ fc w = ψ x := by
      intro w hw
      have hwK : w ∈ K := isClosed_iff_clusterPt.1 (isCompact_box _ _ _).isClosed w (hw.mono (le_principal_iff.2 hKF))
      have hS : {w : ℂ | w.re ∈ Icc 0 m} ∈ F := mem_of_superset hKF fun w hw => hw.1
      have hw' : (𝓝[{w : ℂ | w.re ∈ Icc 0 m}] w ⊓ F).NeBot := by
        have : 𝓝[{w : ℂ | w.re ∈ Icc 0 m}] w ⊓ F = 𝓝 w ⊓ F := by
          rw [nhdsWithin, inf_assoc, inf_eq_right.2 (le_principal_iff.2 hS)]
        rw [this]; exact hw
      have e : fc w = ψ x := tendsto_nhds_unique ((h.cont w hwK.1).mono_left (inf_le_left (b := F))) (hψF.mono_left inf_le_right)
      refine ⟨?_, e⟩
      obtain ⟨b1, b2⟩ := h2 x hx hx0
      by_contra h0
      have hwm : w.re ≠ m := fun e' => b2.ne (by rw [← e]; exact (h.edge w hwK.1).1 e')
      have hwS : w ∈ Sr m := ⟨lt_of_le_of_ne hwK.1.1 (Ne.symm h0), lt_of_le_of_ne hwK.1.2 hwm⟩
      have e2 : f w = ψ x := (h.eq hwS).symm.trans e
      rcases b1 with b1 | b1
      · exact (h.maps hwS).1.ne' (e2 ▸ b1)
      · exact h.off w hwS (e2 ▸ b1)
    obtain ⟨w₀, -, hw₀⟩ := (isCompact_box m ((ψ x).im - 1 - B) ((ψ x).im + 1 + B)).exists_clusterPt (le_principal_iff.2 hKF)
    -- a height between two cluster points is one
    have mid : ∀ w w', ClusterPt w F → ClusterPt w' F → ∀ s ∈ Ioo w.im w'.im, fc (s * Complex.I) = ψ x := by
      intro w w' hw hw' s hs
      set Lv : Set ℂ := {z : ℂ | z.im = s} with hLv
      have hfr : ∃ᶠ z in F, z ∈ Lv := by
        rw [hF, frequently_map]
        refine (nhdsWithin_basis_ball.frequently_iff).2 fun ρ hρ => ?_
        have hconv : IsPreconnected (θ₀ '' (ball x ρ ∩ halfDisk δ)) :=
          ((convex_ball _ _).inter hDconv).isPreconnected.image _ (θd.continuousOn.mono inter_subset_right)
        have hmem : θ₀ '' (ball x ρ ∩ halfDisk δ) ∈ F := image_mem_map (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin)
        have q1 : ∃ᶠ z in F, z.im < s := hw.frequently ((Complex.continuous_im.tendsto w).eventually (gt_mem_nhds hs.1))
        have q2 : ∃ᶠ z in F, s < z.im := hw'.frequently ((Complex.continuous_im.tendsto w').eventually (lt_mem_nhds hs.2))
        obtain ⟨z1, k1, k2⟩ := (q1.and_eventually hmem).exists
        obtain ⟨z2, k3, k4⟩ := (q2.and_eventually hmem).exists
        obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := (hconv.image _ Complex.continuous_im.continuousOn).ordConnected.out ⟨z1, k2, rfl⟩ ⟨z2, k4, rfl⟩ ⟨k1.le, k3.le⟩
        exact ⟨ζ, hζ, e⟩
      have hne : (F ⊓ 𝓟 Lv).NeBot := frequently_mem_iff_neBot.1 hfr
      obtain ⟨v, -, hv⟩ := (isCompact_box m ((ψ x).im - 1 - B) ((ψ x).im + 1 + B)).exists_clusterPt (f := F ⊓ 𝓟 Lv)
        (inf_le_left.trans (le_principal_iff.2 hKF))
      have v1 := clus v (hv.mono inf_le_left)
      have v2 : v.im = s := isClosed_iff_clusterPt.1 (isClosed_eq Complex.continuous_im continuous_const : IsClosed Lv) v (hv.mono inf_le_right)
      have : (s:ℂ) * Complex.I = v := by apply Complex.ext <;> simp [v1.1, v2]
      rw [this]; exact v1.2
    have ax : ∀ w : ℂ, w.re = 0 → (w.im : ℂ) * Complex.I = w := fun w h0 => by apply Complex.ext <;> simp [h0]
    have uniq : ∀ w w', ClusterPt w F → ClusterPt w' F → ¬ w.im < w'.im := by
      intro w w' hw hw' hlt
      obtain ⟨s, hs, hne⟩ := h.nst _ _ hlt
      refine hne ?_
      rw [ax w (clus w hw).1, (clus w hw).2]
      rcases hs.1.lt_or_eq with a1 | a1
      · rcases hs.2.lt_or_eq with a2 | a2
        · exact mid w w' hw hw' s ⟨a1, a2⟩
        · rw [a2, ax w' (clus w' hw').1]; exact (clus w' hw').2
      · rw [← a1, ax w (clus w hw).1]; exact (clus w hw).2
    refine ⟨w₀.im, by rw [ax w₀ (clus w₀ hw₀).1]; exact (clus w₀ hw₀).2, ?_⟩
    rw [ax w₀ (clus w₀ hw₀).1]
    refine (isCompact_box m ((ψ x).im - 1 - B) ((ψ x).im + 1 + B)).le_nhds_of_unique_clusterPt hKF fun w _ hw => ?_
    apply Complex.ext
    · rw [(clus w hw).1, (clus w₀ hw₀).1]
    · exact le_antisymm (not_lt.1 (uniq _ _ hw₀ hw)) (not_lt.1 (uniq _ _ hw hw₀))
  -- the extension
  have hlim : ∀ x ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, ∃ y, Tendsto θ₀ (𝓝[halfDisk δ] x) (𝓝 y) := fun x hx => by
    rcases (show 0 ≤ x.im from hx.1).lt_or_eq with h0 | h0
    · exact ⟨_, (θd.continuousOn x ⟨h0, hx.2⟩).tendsto⟩
    · obtain ⟨y, -, hy⟩ := lim x hx.2 h0.symm; exact ⟨_, hy⟩
  have hcl : QuantumZipper.Hbar ∩ ball (0:ℂ) δ ⊆ closure (halfDisk δ) := by
    rintro x ⟨hx, hxb⟩
    have h1 : x ∈ closure {z : ℂ | 0 < z.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hx
    rw [show halfDisk δ = {z : ℂ | 0 < z.im} ∩ ball (0:ℂ) δ from rfl, inter_comm]
    exact isOpen_ball.inter_closure ⟨hxb, h1⟩
  have hin' : EqOn (extendFrom (halfDisk δ) θ₀) θ₀ (halfDisk δ) := fun x hx =>
    extendFrom_eq (subset_closure hx) (θd.continuousOn x hx).tendsto
  have bdry : ∀ x ∈ ball (0:ℂ) δ, x.im = 0 → ∃ y : ℝ, fc (y * Complex.I) = ψ x ∧ extendFrom (halfDisk δ) θ₀ x = y * Complex.I := fun x hx h0 => by
    obtain ⟨y, e, hy⟩ := lim x hx h0
    exact ⟨y, e, extendFrom_eq (hcl ⟨h0.ge, hx⟩) hy⟩
  refine ⟨extendFrom (halfDisk δ) θ₀, continuousOn_extendFrom hcl hlim, θd.congr hin', ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    rw [hin' ha, hin' hb] at e
    refine hi ha hb ?_
    rw [← (gspec a ha).2, ← (gspec b hb).2]
    exact congrArg f e
  · intro a ha; rw [hin' ha]; exact (gspec a ha).1
  · intro a ha
    rcases (show 0 ≤ a.im from ha.1).lt_or_eq with h0 | h0
    · have h' : a ∈ halfDisk δ := ⟨h0, ha.2⟩
      rw [hin' h']; exact (h.eq (gspec a h').1).trans (gspec a h').2
    · obtain ⟨y, e, e'⟩ := bdry a ha.2 h0.symm; rw [e', e]
  · intro a ha h0
    obtain ⟨y, -, e'⟩ := bdry a ha h0
    rw [e']; simp

end IGBlueprint.Lib.N79_1Dlp
