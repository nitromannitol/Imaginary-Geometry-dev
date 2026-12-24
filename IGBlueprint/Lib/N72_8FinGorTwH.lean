import IGBlueprint.Lib.N72_8FinGorTwG
import IGBlueprint.Lib.N72_8FinGorTwE
import IGBlueprint.Lib.N67_1FinOpn

/-!
# Node 72.8, `TwinStep`: the comparison

`close_go`: two walks which are close to a common real point (`Close`) and restart there go on together, seen in the common plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Tip Ahead Loaded zone zone_open zone_up zone_symm zone_zero upWin real_mem real_of ray_of trans_mem H_sub seen_iff not_seen)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest openingWord diskRadiiNest_valid buffered_common_launch)
open QuantumZipper (Hbar)

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X Y : Curve} {σ : Side} {t v z : ℝ}
  {A : Curve} {b : Steps} {G : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ}
  {A' : Curve} {b' : Steps} {G' : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {r u e : ℝ}
  {GG : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {S : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- A map of the finite plane, on the sphere. -/
def sph (h : ℂ → ℂ) : SphereMap := fun p => pt (h (value p))

theorem sph_cont {h : ℂ → ℂ} {D : Set ℂ} (hc : ContinuousOn h D) {K : Set Sph} (hK : K ⊆ pt '' D) : ContinuousOn (sph h) K := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := hK hp
  have h1 : MapsTo value K D := fun q hq => by obtain ⟨w', hw', rfl⟩ := hK hq; exact hw'
  have h2 : ContinuousWithinAt value K (pt w) := (N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty w)).continuousWithinAt
  exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.comp (g := h) (f := value) (t := D) (hc w hw) h2 h1)

/-- **Two walks which restart close to a common real point go on together.** -/
theorem close_go (hk : 0 < k) (hC : Loaded k C GG S E) (hX : X.Simple) (hY : Y.Simple) (h1 : t ∈ Ioo (0 : ℝ) 1) (h2 : v ∈ Ioo (0 : ℝ) 1)
    (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ')
    (Q : Close X Y A A' φ φ' ψ α σ κ κ' o o' ε ε' y y' ρ' r t v u e) (hrρ : r ≤ ρ)
    (hf : restrictField (win (H ∩ ball (y : ℂ) r)) G = coordField (win (H ∩ ball (y : ℂ) r)) ψ α (chi k) G')
    (hch : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) r → w ∈ b.changes ∨ (ψ w).re ∈ b'.changes → w = y) (hcase : u = o ∧ e = o' ∨ y ∉ b.changes ∧ y' ∉ b'.changes)
    {q q' w₁ w₂ : ℝ} (hq : q ∈ Ioc o 1) (hq' : q' ∈ Ioc o' 1) (RA : Rst C k b (shift G (θ * chi k)) A σ u w₁ q) (RB : Rst C k b' (shift G' (θ * chi k)) A' σ e w₂ q') :
    Ahead X Y t v := by
  obtain ⟨fA, θA, wA, c₁, k₁, F₁, s₁, tA, mA, eA, sA, trA, FA, cA, iA, hs₁, pA, kA⟩ := RA
  obtain ⟨fB, θB, wB, c₂, k₂, F₂, s₂, tB, mB, eB, sB, trB, FB, cB, iB, hs₂, pB, kB⟩ := RB
  obtain ⟨⟨mu, me, ku, ke⟩, hrun, hI, hJ⟩ := Q.before L L' hX hY h1 h2
  obtain ⟨ω₁, τ₁, B₁, a1, a2, a3, a4, a5, a6, a7, a8, xA, a9, a10⟩ := side_of L ⟨Q.hu.1.le, Q.hu.2⟩ hq tA sA trA FA cA iA hs₁ pA
  obtain ⟨ω₂, τ₂, B₂, b1, b2, b3, b4, b5, b6, b7, b8, xB, b9, -⟩ := side_of L' ⟨Q.he.1.le, Q.he.2⟩ hq' tB sB trB FB cB iB hs₂ pB
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := a10 r Q.hin fun v hv => (Q.side v hv).1
  obtain ⟨hx, hxx⟩ := Q.tip L L' hX hY h1 h2 xA xB
  have hT := Q.seen hrρ L L' hX hY h1 h2
  have h := Q.bri
  have hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → 0 < σ.sign * (ψ v).re := fun v hv => (Q.side v hv).2
  have hO := bri_over h tA tB hx hxx hT
  have hL := bri_loc h tA.plate
  have hUo : IsOpen (zone fA y r) := zone_open tA.plate
  have hUb : ∀ {z}, z ∈ zone fA y r → z ∈ Hbar → fA z ∈ ball (y : ℂ) r := fun hz hz' => zone_up hz hz'
  set U := zone fA y r with hU
  have h0U : (0 : ℂ) ∈ U := k7 k3
  have h0U' : ((0 : ℝ) : ℂ) ∈ U := by rwa [Complex.ofReal_zero]
  set P := chg ψ fA fB with hP
  have Pd : DifferentiableOn ℂ P U := loc_trans_diff hL tB.plate hO
  have Pi : InjOn P U := loc_trans_inj hL tB.plate hO
  have P0 : P 0 = 0 := bri_zero h tA tB hx hxx hT hr
  have Pp : 0 < deriv P 0 := by have := loc_trans_deriv hL tB.plate hO h0U'; rwa [Complex.ofReal_zero] at this
  have Ps : ∀ z ∈ U, P (conj z) = conj (P z) := fun z hz => loc_trans_conj hL tB.plate hO hz
  have Pu : ∀ z ∈ U, z ∈ H → P z ∈ H := fun z hz hz' => trans_mem hO hz hz'
  have Pe : ∀ z ∈ U, z ∈ Hbar → fB (P z) = ψ (fA z) := fun z hz hz' => loc_trans_eq hL tB.plate hO hz hz'
  have Pb : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar := fun z hz hz' => by
    show (0 : ℝ) ≤ (P z).im
    by_contra hn
    have := (loc_im_sign hL tB.plate hO hz).2.2 (not_le.1 hn)
    exact absurd (show (0 : ℝ) ≤ z.im from hz') (not_le.2 this)
  have Pr : ∀ z ∈ U, (P z).im = 0 → z.im = 0 := fun z hz h0 => by
    obtain ⟨i1, i2⟩ := loc_im_sign hL tB.plate hO hz
    rcases lt_trichotomy z.im 0 with h3 | h3 | h3
    · have := i2.1 h3; rw [show (N59_1Fin.trans (ψ ∘ fA) fB z).im = 0 from h0] at this; exact absurd this (lt_irrefl _)
    · exact h3
    · have := i1.1 h3; rw [show (N59_1Fin.trans (ψ ∘ fA) fB z).im = 0 from h0] at this; exact absurd this (lt_irrefl _)
  set μ := chgTurn ψ α fA fB θA θB with hμd
  have hμ : Lift (U ∩ H) P μ := loc_trans_lift hL tB.plate hO
  -- the marks
  have mark : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → (fA w).re ∉ b.changes ∧ (ψ (fA w)).re ∉ b'.changes := by
    intro w hw hwU
    have g1 := real_of (tA.im_ray hw)
    have g2 := hUb hwU (real_mem w)
    have g3 := tA.free w hw
    rw [g1] at g2 g3 ⊢
    rw [Complex.ofReal_re]
    generalize (fA w).re = v₀ at g2 g3 ⊢
    have g4 : v₀ ∈ b.changes ∨ (ψ v₀).re ∈ b'.changes → False := fun g5 => by
      have g6 := hch _ g2 g5
      rcases hcase with ⟨h4, -⟩ | h4
      · have g7 : (w₁ : ℂ) = y := OnePoint.coe_injective (xA.symm.trans ((congrArg A.run h4).trans L.real))
        exact g3 (by rw [g6, ← g7]; exact tA.mem)
      · rw [g6, Q.at_, Complex.ofReal_re] at g5
        exact g5.elim h4.1 h4.2
    exact ⟨fun g5 => g4 (Or.inl g5), fun g5 => g4 (Or.inr g5)⟩
  have r0 : ∀ {m : ℝ}, m ∈ σ.ray → m ≠ 0 := fun {m} h3 h4 => by
    rw [h4] at h3; exact absurd (show (0 : ℝ) < σ.sign * 0 from h3) (by simp)
  have hm₁ : ∀ m ∈ wA.marks, (m : ℂ) ∈ K → m = 0 := fun m hm hmK =>
    (k8 m hmK).resolve_right fun h3 => (mark m h3 (k7 hmK)).1 (kA m hm (r0 h3) (tA.free m h3))
  have hm₂ : ∀ m ∈ wB.marks, (m : ℂ) ∈ P '' K → m = 0 := by
    rintro m hm ⟨z, hz, h3⟩
    have h4 := real_of (Pr z (k7 hz) (by rw [h3, Complex.ofReal_im]))
    rw [h4] at hz h3
    rcases k8 _ hz with h5 | h5
    · rw [h5, Complex.ofReal_zero, P0] at h3
      exact Complex.ofReal_injective (h3.symm.trans Complex.ofReal_zero.symm)
    · exfalso
      have h6 : m ∈ σ.ray := by have := (bri_ray h tA tB hx hxx hT hr h5 (k7 hz)).2; rwa [show chg ψ fA fB (z.re : ℂ) = m from h3, Complex.ofReal_re] at this
      have h7 := kB m hm (r0 h6) (tB.free m h6)
      rw [← h3, Pe _ (k7 hz) (real_mem _)] at h7
      exact (mark _ h5 (k7 hz)).2 h7
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hUo) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    exact ⟨_, hwV, bri_flat h tA tB hx hxx hT hr (ray_of σ hs0) hwU⟩
  -- the fields
  have hF : restrictField (upWin hUo) k₁ = coordField (upWin hUo) P μ (chi k) k₂ := by
    rw [eA, eB]; exact bri_field h tA tB hx hxx hT (shift_fld h hf (θ * chi k))
  have hW : openingWord wA = openingWord wB := N67_1Fin.opening_cross hk hUo h0U Pd P0 (Complex.pos_iff.1 Pp).1 Ps (fun z hz => zone_symm hz) Pu Pi hμ hG
    (hC.reads _ mA) (hC.reads _ mB) hF
  -- the second path until its time is in the image of `K`
  have hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K := by
    rw [N47_3Fin.trace_part c₁ le_rfl a1 (a2.le.trans a3)]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨ζ, -, h3, -⟩ := a9 s ⟨hs.1, hs.2.trans a2.le⟩
    exact ⟨ζ, k6 s hs ζ h3, h3.symm⟩
  have hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K) := by
    rw [N47_3Fin.trace_part c₂ le_rfl b1 (b2.le.trans b3)]
    rintro _ ⟨s, hs, rfl⟩
    have hsB : s ∈ Icc 0 B₂ := ⟨hs.1, hs.2.trans b2.le⟩
    have hτB : τ₂ ∈ Icc 0 B₂ := ⟨b1, b2.le⟩
    obtain ⟨z', hz', g2, g3, g4⟩ := b9 s hsB
    have ms : ω₂ s ∈ Icc e o' := ⟨(b8 s hsB).1, by rw [← b7]; exact b5.monotoneOn hsB hτB hs.2⟩
    have ms' : ω₂ s ∈ Icc (o' - ε') (o' + ε') := ⟨me.1.trans ms.1, ms.2.trans L'.ends.2.2⟩
    have g5 := (L'.push ms' g4.symm).2
    have g6 : pt (φ' (fB z')) ∈ X.run '' Icc (κ u) t := by
      rw [hJ, ← g5]
      exact mem_image_of_mem _ ⟨L'.incr.monotoneOn me ms' ms.1, by rw [← L'.mid]; exact L'.incr.monotoneOn ms' L'.ends.2 ms.2⟩
    obtain ⟨p, hp, g7⟩ := g6
    obtain ⟨s', hs', rfl⟩ := L.find mu L.ends.2 Q.hu.2 (p := p) (by rwa [L.mid])
    obtain ⟨s₃, hs₃, rfl⟩ := intermediate_value_Icc a1 (a4.mono (Icc_subset_Icc le_rfl a2.le)) (show s' ∈ Icc (ω₁ 0) (ω₁ τ₁) by rwa [a6, a7])
    have hs₃B : s₃ ∈ Icc 0 B₁ := ⟨hs₃.1, hs₃.2.trans a2.le⟩
    obtain ⟨z₁, hz₁, n1, n2, n3⟩ := a9 s₃ hs₃B
    have hz₁K : z₁ ∈ K := k6 s₃ hs₃ z₁ n1
    have n4 := hUb (k7 hz₁K) hz₁
    obtain ⟨n5, n6⟩ := Q.val _ n4
    have n7 := (L.push ⟨mu.1.trans hs'.1, hs'.2.trans L.ends.2.2⟩ n3.symm).2
    have n8 : fB z' = ψ (fA z₁) := L'.inj g3 n5 (by rw [n6]; exact OnePoint.coe_injective (g7.symm.trans n7))
    refine ⟨z', ⟨z₁, hz₁K, ?_⟩, g2.symm⟩
    have n9 := Q.ne n4 (tA.plate.maps hz₁)
    by_cases m1 : fB z' ∈ N59_1Fin.seen stem0 A' e
    · -- the tip
      have m2 : ω₂ s = e := not_seen (S := stem0) L'.simple ((L'.time L'.ends.1).1.le.trans me.1) ms.1 (ms.2.trans (L'.time L'.ends.2).2.le) g4
        (fun h3 => n9.2 (by rw [← n8]; exact stem_zero h3)) m1
      have m3 : s = 0 := b5.injOn hsB ⟨le_rfl, b1.trans b2.le⟩ (m2.trans b6.symm)
      have m4 : z' = 0 := by
        rw [m3] at g2
        exact (OnePoint.coe_injective ((show pt 0 = c₂.run 0 from sB.symm).trans g2)).symm
      have m5 : X.run (κ (ω₁ s₃)) = X.run (κ u) := by rw [g7, ← g5, m2, hrun]
      have mm : ω₁ s₃ ∈ Icc (o - ε) (o + ε) := ⟨mu.1.trans hs'.1, hs'.2.trans L.ends.2.2⟩
      have m6 : ω₁ s₃ = u := L.incr.injOn mm mu (hX (Ioo_subset_Icc_self (L.maps mm)) (Ioo_subset_Icc_self (L.maps mu)) m5)
      have m7 : s₃ = 0 := a5.injOn hs₃B ⟨le_rfl, a1.trans a2.le⟩ (m6.trans a6.symm)
      have m8 : z₁ = 0 := by
        rw [m7] at n1
        exact (OnePoint.coe_injective ((show pt 0 = c₁.run 0 from sA.symm).trans n1)).symm
      rw [m8, m4, P0]
    · exact (tB.single hz' (Pb _ (k7 hz₁K) hz₁) (n8.trans (Pe _ (k7 hz₁K) hz₁).symm) m1).symm
  -- the common launch
  obtain ⟨i, D₁, D₂, v1, v2, hSeg, -, -, hPP, av1, av2⟩ := buffered_common_launch (k := k) k1 k2 k3 k4 k5 hUo k7 Pd Pi P0 Pp Ps (fun z hz => Pu z hz.1 hz.2) hμ
    (hC.ready _ mA) (hC.ready _ mB) hm₁ hm₂
    (fun V hV h0V => by
      obtain ⟨w, hw, h3⟩ := hG V hV h0V
      exact ⟨w, hw, h3.mono_left (nhdsWithin_mono _ inter_subset_right)⟩)
    hF sA sB trA trB hW (hC.test _ mA) (hC.test _ mB) hC.code (t := τ₁) (u := τ₂) ⟨a1, a2.trans_le a3⟩ ⟨b1, b2.trans_le b3⟩ hret₁ hret₂
  set T := closure (onSphere (diskRadiiNest i).outer.inside)
  have cφ : ContinuousOn (fun w => φ (fA w)) (U ∩ Hbar) :=
    L.diff.continuousOn.comp (tA.plate.cont.mono inter_subset_right) fun w hw => ball_subset_ball hrρ (hUb hw.1 hw.2)
  have cφ' : ContinuousOn (fun w => φ' (fB w)) {w | w ∈ Hbar ∧ fB w ∈ ball (y' : ℂ) ρ'} :=
    L'.diff.continuousOn.comp (tB.plate.cont.mono fun w hw => hw.1) fun w hw => hw.2
  refine launch_ahead (diskRadiiNest_valid i) v1 v2 sA sB trA trB hSeg a1 b1 (a2.trans_le a3) (b2.trans_le b3) av1 av2 (F := sph fun w => φ (fA w)) (G := sph fun w => φ' (fB w))
    (sph_cont cφ ?_) (sph_cont cφ' ?_) ?_ hX hY a2 b2 (ξ := fun s => κ (ω₁ s)) (ζ := fun s => κ' (ω₂ s)) (L.clk.comp a4 fun s hs => ⟨mu.1.trans (a8 s hs).1, (a8 s hs).2⟩)
    (fun s hs s' hs' h3 => L.incr ⟨mu.1.trans (a8 s hs).1, (a8 s hs).2⟩ ⟨mu.1.trans (a8 s' hs').1, (a8 s' hs').2⟩ (a5 hs hs' h3))
    (fun s hs => Ioo_subset_Icc_self (L.maps ⟨mu.1.trans (a8 s hs).1, (a8 s hs).2⟩)) (L'.clk.comp b4 fun s hs => ⟨me.1.trans (b8 s hs).1, (b8 s hs).2⟩)
    (fun s hs s' hs' h3 => L'.incr ⟨me.1.trans (b8 s hs).1, (b8 s hs).2⟩ ⟨me.1.trans (b8 s' hs').1, (b8 s' hs').2⟩ (b5 hs hs' h3))
    (fun s hs => Ioo_subset_Icc_self (L'.maps ⟨me.1.trans (b8 s hs).1, (b8 s hs).2⟩)) (fun s hs => ?_) (fun s hs => ?_) (by show κ (ω₁ τ₁) = t; rw [a7, L.mid])
    (by show κ' (ω₂ τ₂) = v; rw [b7, L'.mid]) (N59_1Fin.arc_run Q.hm).2
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, h3, -⟩ := hPP p hp
    exact ⟨w, hw, h3.symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, -, h3⟩ := hPP p hp
    refine ⟨P w, ⟨Pb w hw.1 hw.2, ?_⟩, h3.symm⟩
    rw [Pe w hw.1 hw.2]; exact (Q.val _ (hUb hw.1 hw.2)).1
  · intro p hp
    obtain ⟨w, hw, h3, h4⟩ := hPP p hp
    show sph (fun w => φ (fA w)) (D₁.embed p) = sph (fun w => φ' (fB w)) (D₂.embed p)
    rw [h3, h4]
    show pt (φ (fA w)) = pt (φ' (fB (P w)))
    rw [Pe w hw.1 hw.2, (Q.val _ (hUb hw.1 hw.2)).2]
  · obtain ⟨ζ, -, h3, -, h4⟩ := a9 s hs
    rw [h3]
    exact ((L.push ⟨mu.1.trans (a8 s hs).1, (a8 s hs).2⟩ h4.symm).2).symm
  · obtain ⟨ζ, -, h3, -, h4⟩ := b9 s hs
    rw [h3]
    exact ((L'.push ⟨me.1.trans (b8 s hs).1, (b8 s hs).2⟩ h4.symm).2).symm

end IGBlueprint.Lib.N72_8Fin
