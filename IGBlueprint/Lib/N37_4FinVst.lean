import IGBlueprint.Lib.N37_4FinLfb
import IGBlueprint.Lib.N37_4FinViA
import IGBlueprint.Lib.N37_4FinRay

/-!
# Node 37.4: the last face has a slit view

`Rays.lfa`: a face without a closing satisfies `Lfa`. `Rays.view_open`: it has a slit view along its banks. `viewStep`: every face which is not
inside the domain has a slit view.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (ofReal_clH)

variable {e e' : PlaneRay} {T T' T₀ s₀ t₀ p : ℝ} {U : Window} {a : Ray} {z₀ : ℂ} {d : SlitFace} {q : Seed}

theorem opn_inj {s₀ t₀ s₁ t₁ : ℝ} (hs : s₀ ∈ Ico (0 : ℝ) 1) (ht : t₀ ∈ Ico (0 : ℝ) 1) (hs' : s₁ ∈ Ico (0 : ℝ) 1) (ht' : t₁ ∈ Ico (0 : ℝ) 1)
    (h0 : s₀ = 0 ↔ t₀ = 0) (h1 : s₁ = 0 ↔ t₁ = 0) (h : opn s₀ t₀ = opn s₁ t₁) : s₀ = s₁ ∧ t₀ = t₁ := by
  unfold opn at h
  have pos : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → x ≠ 0 → x ∈ Ioo (0 : ℝ) 1 := fun hx h => ⟨hx.1.lt_of_ne' h, hx.2⟩
  split_ifs at h with h2 h3 h3
  · exact ⟨h2.trans h3.symm, (h0.1 h2).trans (h1.1 h3).symm⟩
  · obtain ⟨h4, h5⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨lt_strictMono.injOn (pos hs h2) (pos hs' h3) h4, lt_strictMono.injOn (pos ht (mt h0.2 h2)) (pos ht' (mt h1.2 h3)) h5⟩

namespace Rays

/-- **A face without a closing.** -/
theorem lfa (r : Rays U a) (hd : d.valid q U a) (hv : d.closes = none) :
    ∃ T₀ s₀ t₀ z₀, Lfa U a T₀ s₀ t₀ z₀ ∧ points d.C = Out U a ∧ d.opens = opn s₀ t₀ ∧ ∃ T ∈ Alive U a, T₀ < T := by
  have hC : points d.C = Out U a := hd.2.2.2.2 hv
  obtain ⟨z₀, hz⟩ := face_ne hd
  rw [hC] at hz
  obtain ⟨T₁, hT₁, -, h2⟩ := r.tail hz (K₀ := ∅) isCompact_empty (empty_subset _)
  obtain ⟨T₂, hT₂, h3⟩ := r.no_late hz
  obtain ⟨T, hT, h4, h5⟩ := exists_two hT₁ hT₂
  obtain ⟨e, m⟩ := r.mate T hT
  have hp : ∀ T', T ≤ T' → ∀ v, pinchAt U a v → v.1 ≤ T' ∧ v.2 ≤ T' := fun T' h v hv' =>
    ⟨(h3 v hv').1.trans (h5.trans h), (h3 v hv').2.trans (h5.trans h)⟩
  obtain ⟨-, s₀, t₀, L, ho⟩ := of_valid_none hd hv m (hp T le_rfl)
  obtain ⟨T', hT', h6⟩ := r.later hT
  refine ⟨T, s₀, t₀, z₀, ⟨r, hz, L.s0.1, L.t0.1, fun t ht htT => h2 t ht (h4.trans_lt htT), fun T' hT' h e' m' => ?_⟩, hC, ho, T', hT', h6⟩
  obtain ⟨-, s₁, t₁, L', ho'⟩ := of_valid_none hd hv m' (hp T' h.le)
  obtain ⟨h7, h8⟩ := opn_inj L.s0 L.t0 L'.s0 L'.t0 (L.zero_iff m.ln) (L'.zero_iff m'.ln) (ho.symm.trans ho')
  rw [h7, h8]; exact L'

/-- **The last face has a slit view along its banks.** -/
theorem view_open (r : Rays U a) (hd : d.valid q U a) (hv : d.closes = none) : ∃ v : SlitView, v.followsBanks d U a := by
  obtain ⟨T₀, s₀, t₀, z₀, F, hC, ho, T, hT, hT0⟩ := r.lfa hd hv
  obtain ⟨φ, g, h1, h2, h3, h4, h5, h6, h7⟩ := F.exists_chart ⟨⟨T, hT, hT0⟩⟩
  set P := posn U a T₀ s₀ t₀ with hP
  have Po : IsOpen P := isOpen_iUnion fun _ => isOpen_Ioo
  have Pc : OrdConnected P := ⟨fun x hx y hy z hz => by
    obtain ⟨i, h1, h2⟩ := posn_dir hx hy
    exact mem_iUnion.2 ⟨i, ordConnected_Ioo.out h1 h2 hz⟩⟩
  have P0 : (0 : ℝ) ∈ P := by
    obtain ⟨e, m⟩ := r.mate T hT
    obtain ⟨Y, C⟩ := F.cht m hT0
    exact mem_iUnion.2 ⟨⟨T, hT, hT0⟩, C.zero_mem⟩
  -- the positions of the live times
  have onR : ∀ s ∈ Alive U a, d.between .right s → ∃ p ∈ P, 0 < p ∧ ck s₀ p = s := fun s hs hb => by
    have h8 : 0 < s₀ → lt s₀ < s := fun h => hb.1 (lt s₀, lt t₀) (by rw [ho]; exact ite_eq_right h.ne')
    obtain ⟨T', hT', h9⟩ := r.later hs
    obtain ⟨T'', hT'', h10, h11⟩ := exists_two hT hT'
    refine ⟨ik s₀ s, mem_iUnion.2 ⟨⟨T'', hT'', hT0.trans_le h10⟩, ?_, ik_mono _ (h9.trans_le h11)⟩, ik_pos F.s0 h8, ck_ik _ _⟩
    obtain ⟨e, m⟩ := r.mate T'' hT''
    obtain ⟨Y, C⟩ := F.cht m (hT0.trans_le h10)
    exact (neg_lt_zero.2 C.k2).trans (ik_pos F.s0 h8)
  have onL : ∀ s ∈ Alive U a, d.between .left s → ∃ p ∈ P, p < 0 ∧ ck t₀ (-p) = s := fun s hs hb => by
    have hst : 0 < t₀ → s₀ ≠ 0 := fun h h' => by
      obtain ⟨e, m⟩ := r.mate T hT
      exact h.ne' (((F.lst T hT hT0 e m).zero_iff m.ln).1 h')
    have h8 : 0 < t₀ → lt t₀ < s := fun h => hb.1 (lt s₀, lt t₀) (by rw [ho]; exact ite_eq_right (hst h))
    obtain ⟨T', hT', h9⟩ := r.later hs
    obtain ⟨T'', hT'', h10, h11⟩ := exists_two hT hT'
    have h12 := ik_pos F.t0 h8
    refine ⟨-ik t₀ s, mem_iUnion.2 ⟨⟨T'', hT'', hT0.trans_le h10⟩, neg_lt_neg (ik_mono _ (h9.trans_le h11)), ?_⟩, neg_lt_zero.2 h12,
      by rw [neg_neg]; exact ck_ik _ _⟩
    obtain ⟨e, m⟩ := r.mate T'' hT''
    obtain ⟨Y, C⟩ := F.cht m (hT0.trans_le h10)
    exact (neg_lt_zero.2 h12).trans C.k1
  have live : ∀ p ∈ P, (0 < p → ck s₀ p ∈ Alive U a) ∧ (p < 0 → ck t₀ (-p) ∈ Alive U a) := fun p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨fun h => N28_2Fin.low_alive i.2.1 ((ck_lt_iff h).2 hi.2).le,
      fun h => N28_2Fin.low_alive i.2.1 ((ck_lt_iff (by linarith)).2 (by linarith [hi.1])).le⟩
  -- the inverse of the positions
  set γ : ℝ → ℝ := Function.invFunOn g P with hγ
  have γg : ∀ p ∈ P, γ (g p) = p := fun p hp =>
    h4.injOn (Function.invFunOn_mem (mem_image_of_mem g hp)) hp (Function.invFunOn_eq (mem_image_of_mem g hp))
  have sgn : ∀ p ∈ P, (0 < g p ↔ 0 < p) ∧ (g p < 0 ↔ p < 0) := fun p hp =>
    ⟨by conv_lhs => rw [← h6]
        exact h4.lt_iff_lt P0 hp, by conv_lhs => rw [← h6]
                                     exact h4.lt_iff_lt hp P0⟩
  -- the continuous chart
  set ψ := extendFrom H φ with hψ
  have hψH : ∀ z ∈ H, ψ z = φ z := fun z hz => extendFrom_eq (subset_closure hz) (h1.continuousOn z hz)
  have hψI : ∀ p ∈ P, ψ (g p : ℂ) = bdp U a s₀ t₀ p := fun p hp => extendFrom_eq (ofReal_clH _) (h7 p hp)
  have A : Acc U a d ψ (g '' P) (fun x => ck s₀ (γ x)) (fun x => ck t₀ (-γ x)) := {
    op := Bd.image_open Po h4 h5
    oc := (Pc.isPreconnected.image g h5).ordConnected
    z0 := ⟨0, P0, h6⟩
    diff := h1.congr hψH
    inj := fun z hz w hw h => h2 hz hw (by rw [← hψH z hz, ← hψH w hw]; exact h)
    maps := fun z hz => by rw [hC, hψH z hz]; exact h3 hz
    cont := by
      refine continuousOn_extendFrom (union_subset subset_closure ?_) ?_
      · rintro _ ⟨x, -, rfl⟩; exact ofReal_clH x
      · rintro z (hz | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
        · exact ⟨_, h1.continuousOn z hz⟩
        · exact ⟨_, h7 p hp⟩
    open0 := by
      have h8 := hψI 0 P0
      rw [h6, Complex.ofReal_zero] at h8
      rw [h8, ho]
      unfold bdp opn
      rw [ite_eq_left rfl]
      split_ifs <;> rfl
    rv := by
      rintro _ ⟨p, hp, rfl⟩ h0
      have h8 := (sgn p hp).1.1 h0
      simp only [γg p hp]
      refine ⟨(live p hp).1 h8, ⟨fun u hu => ?_, fun v hv' => by rw [hv] at hv'; simp at hv'⟩, ?_⟩
      · rw [ho] at hu
        obtain ⟨h9, rfl⟩ := opn_some hu
        exact ck_low h8 (F.s0.lt_of_ne' h9)
      · rw [hψI p hp]; unfold bdp; rw [ite_eq_right h8.ne', ite_eq_left h8]
    rm := by
      rintro _ ⟨⟨p, hp, rfl⟩, hp0⟩ _ ⟨⟨p', hp', rfl⟩, hp0'⟩ h
      simp only [γg p hp, γg p' hp']
      exact ck_mono _ ((sgn p hp).1.1 hp0) ((sgn p' hp').1.1 hp0') ((h4.lt_iff_lt hp hp').1 h)
    rs := fun s hs hb => by
      obtain ⟨p, hp, h8, h9⟩ := onR s hs hb
      exact ⟨g p, mem_image_of_mem _ hp, (sgn p hp).1.2 h8, by simp only [γg p hp]; exact h9⟩
    lv := by
      rintro _ ⟨p, hp, rfl⟩ h0
      have h8 := (sgn p hp).2.1 h0
      simp only [γg p hp]
      refine ⟨(live p hp).2 h8, ⟨fun u hu => ?_, fun v hv' => by rw [hv] at hv'; simp at hv'⟩, ?_⟩
      · rw [ho] at hu
        obtain ⟨h9, rfl⟩ := opn_some hu
        refine ck_low (by linarith) (F.t0.lt_of_ne' fun h' => h9 ?_)
        obtain ⟨e, m⟩ := r.mate T hT
        exact ((F.lst T hT hT0 e m).zero_iff m.ln).2 h'
      · rw [hψI p hp]; unfold bdp; rw [ite_eq_right h8.ne, ite_eq_right h8.not_gt]
    lm := by
      rintro _ ⟨⟨p, hp, rfl⟩, hp0⟩ _ ⟨⟨p', hp', rfl⟩, hp0'⟩ h
      simp only [γg p hp, γg p' hp']
      have a1 := (sgn p hp).2.1 hp0
      have a2 := (sgn p' hp').2.1 hp0'
      exact ck_mono _ (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (neg_lt_neg ((h4.lt_iff_lt hp hp').1 h))
    ls := fun s hs hb => by
      obtain ⟨p, hp, h8, h9⟩ := onL s hs hb
      exact ⟨g p, mem_image_of_mem _ hp, (sgn p hp).2.2 h8, by simp only [γg p hp]; exact h9⟩ }
  exact A.view r hd

end Rays

/-- **`ViewStep`.** -/
theorem viewStep : ViewStep := by
  intro p U Ω _ d m P hd
  refine (ae_rays d m P hd).mono fun x r f hf _ => ?_
  rcases hv : f.closes with _ | v
  · exact r.view_open hf hv
  · exact r.view_closed hf hv

end IGBlueprint.Lib.N37_4Fin
