import IGBlueprint.Lib.N79_1RulWalAll
import IGBlueprint.Lib.N79_1RulWalFrm
import IGBlueprint.Lib.N79_1RulLevTrn

/-!
# `WallStep` (step 1b of 79.1): the chart of a disk in the plane

`chart_good`: for a disk of the held line the chart, read in the plane, has the data `Good`. `later`: the exit is behind the entrance on the
lower line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_2 N29_5Fin N79_1RulHld

/-- The order of first times is the order on the line. -/
theorem later {B : Curve} {F : ℝ → ℂ} {M a a' : ℝ} (hF : ProperLine F) (hB : Reads B F M) (hs : B.start = pt (F 0))
    (h0 : ∀ t < 0, (F t).re < 0) (ha : pt (F a) ∈ B.trace) (ha' : pt (F a') ∈ B.trace)
    (h : B.firstTime {pt (F a)} < B.firstTime {pt (F a')}) : a < a' := by
  by_contra hc
  have hc := not_lt.1 hc
  have inv : ∀ t, Function.invFun F (F t) = t := Function.leftInverse_invFun hF.inj
  have hv : ∀ t ∈ Icc (0:ℝ) 1, pt (value (B.run t)) = B.run t := fun t ht => by
    obtain ⟨z, hz⟩ := exists_pt (fun h => hB.pole (h ▸ ⟨t, ht, rfl⟩) : B.run t ≠ pole)
    rw [hz]; rfl
  have hr : ∀ t ∈ Icc (0:ℝ) 1, value (B.run t) ∈ range F := fun t ht =>
    ((hB.mem _).1 (by rw [hv t ht]; exact ⟨t, ht, rfl⟩)).1
  have hvc : ContinuousOn (fun t => value (B.run t)) (Icc 0 1) :=
    pt_emb.isInducing.continuousOn_iff.2 ((N17_2Window.continuous_run B).continuousOn.congr fun t ht => hv t ht)
  have hg : ContinuousOn (fun t => Function.invFun F (value (B.run t))) (Icc 0 1) := (continuousOn_time hF).comp hvc hr
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec ha
  have ha0 : 0 ≤ a' := by
    by_contra hn
    exact absurd ((hB.mem _).1 ha').2.1 (not_le.2 (h0 _ (not_le.1 hn)))
  have e0 : Function.invFun F (value (B.run 0)) = 0 := by rw [show B.run 0 = _ from hs]; exact inv 0
  have e1 : Function.invFun F (value (B.run (B.firstTime {pt (F a)}))) = a := by rw [h2]; exact inv a
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc h1.1 (hg.mono (Icc_subset_Icc_right h1.2))
    (show a' ∈ Icc _ _ by simp only [e0, e1]; exact ⟨ha0, hc⟩)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans h1.2⟩
  have e2 : B.run t = pt (F a') := by
    rw [← hv t htI, ← Function.invFun_eq (hr t htI)]; exact congrArg (fun s => pt (F s)) e
  have h3 : B.firstTime {pt (F a')} ≤ t := csInf_le ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩ (Or.inr ⟨htI, e2⟩)
  linarith [ht.2]

theorem dev_neg {l : ℝ → ℂ} {s₀ H t : ℝ} (ht : t < 0) : (dev l s₀ H t).re < 0 := by rw [dev_left ht.le]; simpa using ht

variable {I : AnnularCut} {A : Curve} {second : Bool} {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ} {D : Chamber}

theorem duet_of {B C : Curve} (P : N79_1RulHld.Frame I B C l l' e e' s₀ s₀' h₀ Y Y') :
    Duet (dev l s₀ h₀) (dev l' s₀' h₀) (2 - s₀) (2 - s₀') h₀ I.modulus Y Y' := by
  have X := P.X
  refine ⟨side_dev X.D X.wide X.s1 X.re X.right, side_dev X.D' X.wide X.s1' X.re' X.right', X.new, X.ends, fun t ht => dev_left ht,
    fun t ht => dev_left ht, fun t ht => ?_, fun t ht => ?_, X.wide⟩
  · rcases le_total t 1 with h | h
    · rw [dev_mid ht h]; simp
    · rw [dev_right X.D.re0 h]; exact X.D.pos _ (by linarith [X.D.s0])
  · rcases le_total t 1 with h | h
    · rw [dev_mid ht h]; simp
    · rw [dev_right X.D'.re0 h]; exact X.D'.pos _ (by linarith [X.D'.s0])

/-- A component between the old lines. -/
theorem cel_of {B C : Curve} (P : N79_1RulHld.Frame I B C l l' e e' s₀ s₀' h₀ Y Y') {U : Set ℂ}
    (hU : IsComp (Duo.room l l' s₀ s₀' h₀ I.modulus) U) (hG : U ⊆ Gap l l') : Cel (dev l s₀ h₀) (dev l' s₀' h₀) I.modulus U := by
  have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room l l' s₀ s₀' h₀ I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
    obtain ⟨z, hz, rfl⟩ := hU
    rintro V hV hVR ⟨w, hw1, hw2⟩
    rw [connectedComponentIn_eq hw2]
    exact hV.subset_connectedComponentIn hw1 hVR
  have hR : U ⊆ Duo.room l l' s₀ s₀' h₀ I.modulus := by obtain ⟨z, hz, rfl⟩ := hU; exact connectedComponentIn_subset _ _
  refine ⟨by obtain ⟨z, hz, rfl⟩ := hU; exact isPreconnected_connectedComponentIn, P.X.comp_gap hR hG hmax, fun z hz => (hR hz).1,
    fun w hw hn hre => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have hwR : w ∈ Duo.room l l' s₀ s₀' h₀ I.modulus := ⟨hre, hc.1, hc.2⟩
  have ho := P.isOpen_room.connectedComponentIn (x := w)
  obtain ⟨v, hv⟩ := mem_closure_iff.1 hw _ ho (mem_connectedComponentIn hwR)
  exact hn (hmax _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨v, hv⟩ (mem_connectedComponentIn hwR))

/-- The chart of `D` in the plane. -/
structure Plane (I : AnnularCut) (D : Chamber) (f : ℂ → ℂ) (l l' : ℝ → ℂ) : Prop where
  far : pole ∉ closure D.U
  val : ∀ z ∈ closure H, D.chart (pt z) = pt (f z)
  diff : DifferentiableOn ℂ f H
  cont : ContinuousOn f (closure H)
  inj : InjOn f (closure H)
  gap : ∀ z ∈ H, f z ∈ Gap l l'
  strip : ∀ z ∈ H, (f z).re ∈ Ioo 0 I.modulus

theorem chart_good (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) :
    ∃ (Fh Kh : ℝ → ℂ) (T₁ T₁' h h' a a' b b' : ℝ), Plane I D (localCoord D.chart) l l' ∧ 0 ≤ a ∧ 0 ≤ b ∧
      D.enter = pt (dev l s₀ h₀ a) ∧ dev l s₀ h₀ a = dev l' s₀' h₀ b ∧
      Good (localCoord D.chart) (dev l s₀ h₀) (dev l' s₀' h₀) Fh Kh (2 - s₀) (2 - s₀') T₁ T₁' I.modulus Y Y' h h' a a' b b' := by
  have P := X.P
  have hD' : D ∈ chambers I (I.pieces A second).1 (I.pieces A second).2 (I.gap A second) := hD
  rw [X.gap] at hD'
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD'
  obtain ⟨U, eU, hU⟩ := P.read d1
  have hG : U ⊆ Gap l l' := fun z hz => by
    obtain ⟨w, hw, h1⟩ := d3 (eU ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
    rwa [← pt_emb.injective h1]
  have C := cel_of P hU hG
  have Dt := duet_of P
  have hcomp : IsCompact (closure U) := (C.bdd Dt).isCompact_closure
  have hclU : closure D.U ⊆ pt '' closure U := by
    rw [eU]
    exact closure_minimal (image_mono subset_closure) (hcomp.image pt_emb.continuous).isClosed
  have hpole : pole ∉ closure D.U := fun h => by
    obtain ⟨z, -, h1⟩ := hclU h; exact OnePoint.coe_ne_infty z h1
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half (mem_cl.1 hz)
  have pc : ∀ {x : Sph}, x ∈ closure D.U → pt (value x) = x := fun {x} hx => by
    obtain ⟨w, -, rfl⟩ := hclU hx; rfl
  have him : ∀ {x : Sph}, x ∈ closure half → D.chart x ∈ closure D.U := fun {x} hx => N79_1Rul.chart_image d2 ⟨x, hx, rfl⟩
  set f := localCoord D.chart with hf
  have hv : ∀ z ∈ closure H, D.chart (pt z) = pt (f z) := fun z hz => (pc (him (hcl z hz))).symm
  have hc : ContinuousOn f (closure H) := pt_emb.isInducing.continuousOn_iff.2
    (((N79_1Rul.chart_cont d2).comp pt_emb.continuous.continuousOn hcl).congr fun z hz => (hv z hz).symm)
  have hi : InjOn f (closure H) := fun z hz w hw h => pt_emb.injective
    (N79_1Rul.chart_inj d2 (hcl z hz) (hcl w hw) (by rw [hv z hz, hv w hw, h]))
  have hfU : f '' H = U := by
    refine pt_emb.injective.image_injective ?_
    rw [← eU, ← (N79_1Rul.chart_strip d2).1.1.1.2.2.1.image_eq]
    show pt '' (f '' H) = D.chart '' (pt '' H)
    rw [image_image, image_image]
    exact image_congr fun z hz => (hv z (subset_closure hz)).symm
  have hlv : D.chart pole = D.leave := (N79_1Rul.chart_strip d2).1.2.2
  obtain ⟨q, hq⟩ := exists_pt (fun h => hpole (h ▸ N79_1Rul.leave_mem d2) : D.leave ≠ pole)
  have hl : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 q) := by
    rw [pt_emb.isInducing.tendsto_nhds_iff, ← hq, ← hlv]
    have h1 : Tendsto pt (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ inf_le_left
        rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      · exact (eventually_principal.2 hcl).filter_mono inf_le_right
    refine ((N79_1Rul.chart_cont d2 pole N1_1.pole_mem_closure_half).tendsto.comp h1).congr' ?_
    exact (eventually_principal.2 hv).filter_mono inf_le_right
  have hinf : ∀ z ∈ closure H, f z ≠ q := fun z hz h => by
    have := N79_1Rul.chart_inj d2 (hcl z hz) N1_1.pole_mem_closure_half (by rw [hv z hz, hlv, hq, h])
    exact OnePoint.coe_ne_infty z this
  have h00 : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
  have hen : D.enter = pt (f 0) := (N79_1Rul.chart_zero d2).symm.trans (hv 0 h00)
  obtain ⟨⟨a, ha⟩, ha0⟩ := (P.B.mem (f 0)).1 (hen ▸ d4.1)
  obtain ⟨⟨b, hb⟩, -⟩ := (P.C.mem (f 0)).1 (hen ▸ d4.2)
  have hab : dev l s₀ h₀ a = dev l' s₀' h₀ b := ha.trans hb.symm
  have a0 : 0 ≤ a := by
    by_contra h; have := dev_neg (l := l) (s₀ := s₀) (H := h₀) (not_le.1 h); rw [ha] at this; linarith [ha0.1]
  have b0 : 0 ≤ b := by
    by_contra h; have := dev_neg (l := l') (s₀ := s₀') (H := h₀) (not_le.1 h); rw [hb] at this; linarith [ha0.1]
  have hx : (∃ a' b', a < a' ∧ q = dev l s₀ h₀ a' ∧ q = dev l' s₀' h₀ b') ∨ q.re = I.modulus := by
    rcases d5 with ⟨z, hz, h1⟩ | ⟨h1, h2⟩
    · right; rw [← pt_emb.injective (h1.trans hq)]; exact hz
    · left
      rw [hq] at h1
      obtain ⟨⟨a', ha'⟩, -⟩ := (P.B.mem q).1 h1.1
      obtain ⟨⟨b', hb'⟩, -⟩ := (P.C.mem q).1 h1.2
      refine ⟨a', b', ?_, ha'.symm, hb'.symm⟩
      refine later P.X.D.dev_proper P.B (X.start.trans ?_) (fun t ht => dev_neg ht) (by rw [ha, ← hen]; exact d4.1)
        (by rw [ha']; exact h1.1) (by rw [ha, ha', ← hen, ← hq]; exact h2)
      rw [dev_left le_rfl]; simp
  obtain ⟨Fh, Kh, T₁, T₁', h, h', a', b', G⟩ := C.wall Dt (P.X.contacts C.conn C.gap) hc hi hfU hl hinf ha.symm hab hx
  refine ⟨Fh, Kh, T₁, T₁', h, h', a, a', b, b', ⟨hpole, hv, (N79_1Rul.disk_map hD).1, hc, hi, fun z hz => hG (hfU ▸ ⟨z, hz, rfl⟩),
    fun z hz => C.strip _ (hfU ▸ ⟨z, hz, rfl⟩)⟩, a0, b0, by rw [ha]; exact hen, hab, G⟩

end IGBlueprint.Lib.N79_1RulWal
