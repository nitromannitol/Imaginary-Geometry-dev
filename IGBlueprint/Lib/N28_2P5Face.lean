import IGBlueprint.Lib.N28_2P5Ret

/-!
# Node 28.2, the landing chart: the corner in a face of the crosscut

`Frame.site`: the corner at a landing `τ` after the base, between the own arc `[g, τ]` and the arc of the loop which
bounds the face `E` of the passage. `Past.site_ret`: this gives a `Site` at every contact after the base. The passage
lies either in the face at the arc of the loop after the landing point, or, when it does not touch the loop again,
in the face at the arc of the loop before the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve

variable {a : Passage} {u t S s y δ : ℝ} {D : Set ℂ} {g w τ yg yτ η l r : ℝ}

section

variable (h : Past a u t S) (F : Frame a u t S s y δ D g w τ yg yτ η l r)
include h F

omit h in
theorem Frame.τS : τ < S := by linarith [F.τs, F.ηp, F.ηS]

omit h in
theorem Frame.tτ : t < τ := F.tg.trans_lt (F.gw.trans F.wτ)

/-- The crosscut. -/
theorem Frame.cut : IsArcFrom (a.pos ∘ seg g τ) (a.pos yg) (a.pos yτ) ∧ arc (a.pos ∘ seg g τ) = a.pos '' Icc g τ ∧
    a.pos '' Icc g τ ∩ a.pos '' Icc u t ⊆ {a.pos yg, a.pos yτ} ∧
    arcInt (a.pos ∘ seg g τ) ⊆ jordanOut (a.pos '' Icc u t) := by
  have hgτ : g < τ := F.gw.trans F.wτ
  have hτS := F.τS
  have h1 : uIcc g τ = Icc g τ := uIcc_of_le hgτ.le
  have hsub : Icc g τ ⊆ Icc t S := Icc_subset_Icc F.tg hτS.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← F.eg, ← F.eτ]
    exact arcFrom_seg hgτ.ne (by rw [h1]; exact h.cont.mono (hsub.trans (Icc_subset_Icc_left h.ut.le)))
      (by rw [h1]; exact h.inj'.mono hsub)
  · rw [arc_seg hgτ.ne, h1]
  · rintro _ ⟨⟨v, hv, rfl⟩, hvL⟩
    rcases hv.1.eq_or_lt with h2 | h2
    · left; rw [← h2, F.eg]
    · rcases hv.2.eq_or_lt with h3 | h3
      · right; rw [h3, F.eτ]; rfl
      · exact absurd hvL (F.free v ⟨h2, h3⟩)
  · rintro _ ⟨x, hx, rfl⟩
    have h2 : seg g τ x ∈ Ioo g τ := by
      unfold seg
      constructor <;> nlinarith [hx.1, hx.2]
    exact h.out_of_off ⟨F.tg.trans_lt h2.1, h2.2.le.trans hτS.le⟩ (F.free _ h2)

/-- The contacts up to `g` are at most `yg`. -/
theorem Frame.before {v y' : ℝ} (hv : v ∈ Icc t g) (hy' : y' ∈ Ioo yg t) : a.pos v ≠ a.pos y' := by
  intro h1
  have huy := F.uy
  have hy'I : y' ∈ Icc u t := ⟨by linarith [hy'.1], hy'.2.le⟩
  rcases hv.1.eq_or_lt with h2 | h2
  · rw [← h2, ← h.base] at h1
    have := h.inj ⟨le_rfl, h.ut⟩ ⟨by linarith [hy'.1], hy'.2⟩ h1
    linarith [hy'.1]
  · have hgI := F.gS (h2.trans_le hv.2)
    have hvI : v ∈ Ioc t S := ⟨h2, hv.2.trans hgI.2⟩
    have hygI : yg ∈ Icc u t := ⟨huy, by linarith [F.yy, F.yt]⟩
    rcases hv.2.eq_or_lt with h3 | h3
    · have := h.inj ⟨huy, by linarith [F.yy, F.yt]⟩ ⟨hy'I.1, hy'.2⟩ (by rw [← F.eg, ← h3, h1])
      linarith [hy'.1]
    · have := (h.order v hvI g hgI y' hy'I yg hygI h1 F.eg).2.2 h3
      linarith [hy'.1]

/-- **The corner in a face.** The arc `β` of the loop starts at the landing point as `ρ ↦ yτ + ρ d`. -/
theorem Frame.site {β : ℝ → ℂ} {ε' d : ℝ} {E : Set ℂ} (hβ : IsArcFrom β (a.pos yg) (a.pos yτ))
    (hβL : arc β ⊆ a.pos '' Icc u t) (hε' : ε' ∈ Ioo (0 : ℝ) 1)
    (hβv : ∀ ρ ∈ Ioo (0 : ℝ) 1, β (1 - ρ * ε') = a.pos (yτ + ρ * d))
    (hd : ∀ ρ ∈ Ioo (0 : ℝ) 1, yτ + ρ * d ∈ Ioo yg t ∧ a.pos (yτ + ρ * d) ∈ D)
    (hE : E = jordanIn (arc (a.pos ∘ seg g τ) ∪ arc β) ∨ E = jordanOut (arc (a.pos ∘ seg g τ) ∪ arc β))
    (hEo : E ⊆ jordanOut (a.pos '' Icc u t))
    (hp : ∀ v ∈ Ioc τ (s + η), a.pos v ∈ E ∨ ∃ ρ ∈ Ioo (0 : ℝ) 1, a.pos v = a.pos (yτ + ρ * d))
    (hyI : Icc (y - δ) (y + δ) ⊆ a.I) (hyδ : y + δ < s - δ) :
    ∃ Γ j c, Site a u t s y δ D Γ E j τ η c := by
  obtain ⟨c1, c2, c3, c4⟩ := F.cut h
  have hgτ : g < τ := F.gw.trans F.wτ
  have hτS := F.τS
  have htτ := F.tτ
  have hut := h.ut
  have hc3 : arc (a.pos ∘ seg g τ) ∩ arc β ⊆ {a.pos yg, a.pos yτ} := by
    rw [c2]; exact (inter_subset_inter_right _ hβL).trans c3
  have m1 : 0 < τ - g := by linarith
  have m2 : 0 < τ - w := by linarith [F.wτ]
  have he : (τ - w) / (τ - g) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos m2 m1, (div_lt_one m1).2 (by linarith [F.gw])⟩
  set j := turn (a.pos ∘ seg g τ) β ((τ - w) / (τ - g)) ε' with hj
  have j1 : ∀ ρ ≤ 0, j ρ = a.pos (τ + ρ * (τ - w)) := fun ρ hρ => by
    rw [hj, turn_neg hρ]
    simp only [Function.comp_apply, seg]
    congr 1; field_simp; ring
  have j2 : ∀ ρ ∈ Ioo (0 : ℝ) 1, j ρ = a.pos (yτ + ρ * d) := fun ρ hρ => by
    rw [hj, turn_pos hρ.1, hβv ρ hρ]
  have jm : ∀ ρ ∈ Ioo (-1 : ℝ) 1, ρ ≤ 0 → τ + ρ * (τ - w) ∈ Ioc w τ := fun ρ hρ h1 => by
    constructor <;> nlinarith [hρ.1]
  have hI : Icc u S ⊆ a.I := h.sub
  have hτI : τ ∈ Icc t S := ⟨htτ.le, hτS.le⟩
  have hXW : a.pos '' Icc g τ ⊆ a.earlier τ := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_earlier (hI ⟨by linarith [hv.1, F.tg], by linarith [hv.2]⟩) hv.2
  have hLW : a.pos '' Icc u t ⊆ a.earlier τ := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_earlier (hI ⟨hv.1, by linarith [hv.2]⟩) (by linarith [hv.2])
  have hΓ : arc (a.pos ∘ seg g τ) ∪ arc β ⊆ a.earlier τ := union_subset (c2 ▸ hXW) (hβL.trans hLW)
  -- the past in the face
  have hWE : ∀ z ∈ a.earlier τ, z ∈ E → z ∈ a.pos '' Icc t g := fun z hz hzE => by
    obtain ⟨v, hv, rfl⟩ := h.earlier_out hτI hz (hEo hzE)
    rcases le_total v g with h1 | h1
    · exact ⟨v, ⟨hv.1, h1⟩, rfl⟩
    · refine absurd (Or.inl ?_) (side_off hE hzE)
      rw [c2]; exact ⟨v, ⟨h1, hv.2⟩, rfl⟩
  have hKc : IsCompact (a.pos '' Icc t g) := isCompact_Icc.image_of_continuousOn
    (h.cont.mono (Icc_subset_Icc hut.le (by linarith)))
  refine ⟨arc (a.pos ∘ seg g τ) ∪ arc β, j, τ - w, ?_⟩
  constructor
  · constructor
    · exact F.Do
    · exact F.Dc
    · exact F.Db
    · exact isClosed_closure
    · exact earlier_conn h.path τ
    · exact fun h1 => F.uD (h1 (hLW ⟨u, ⟨le_rfl, hut.le⟩, rfl⟩))
    · exact isJordanCurve_arc_union c1 hβ hc3
    · exact hE
    · exact hΓ
    · exact turn_cont c1 hβ he hε'
    · exact turn_inj c1 hβ he hε' hc3
    · exact fun ρ hρ => turn_mem he hε' hρ
    · exact turn_rest c1 hβ he hε' hc3
    · intro ρ hρ
      rcases le_or_gt ρ 0 with h1 | h1
      · rw [j1 ρ h1]
        have := jm ρ hρ h1
        exact F.pD _ ⟨this.1.le, by linarith [this.2, F.τs, F.ηp]⟩
      · rw [j2 ρ ⟨h1, hρ.2⟩]; exact (hd ρ ⟨h1, hρ.2⟩).2
    · intro ρ hρ h1
      have h2 : j ρ ∈ a.pos '' Icc t g := by
        have := closure_minimal (fun z hz => hWE z hz.1 hz.2) hKc.isClosed h1
        exact this
      obtain ⟨v, hv, h3⟩ := h2
      rcases le_or_gt ρ 0 with h4 | h4
      · rw [j1 ρ h4] at h3
        have h5 := jm ρ hρ h4
        have := h.inj' ⟨hv.1, by linarith [hv.2]⟩ ⟨by linarith [h5.1, F.tg, F.gw], by linarith [h5.2]⟩ h3
        linarith [hv.2, h5.1, F.gw]
      · rw [j2 ρ ⟨h4, hρ.2⟩] at h3
        exact F.before h hv (hd ρ ⟨h4, hρ.2⟩).1 h3
    · linarith [F.τs, F.ηp]
    · exact h.cont.mono (Icc_subset_Icc (by linarith) F.ηS)
    · rw [j1 0 le_rfl]; simp
    · intro v hv
      refine ⟨F.pD v ⟨by linarith [hv.1, F.wτ], hv.2⟩, ?_⟩
      rcases hp v hv with h1 | ⟨ρ, hρ, h1⟩
      · exact Or.inl ⟨h1, h.not_earlier hτI ⟨hv.1, hv.2.trans F.ηS⟩ (hEo h1)⟩
      · exact Or.inr ⟨ρ, ⟨by linarith [hρ.1], hρ.2⟩, by rw [j2 ρ hρ, h1]⟩
  · exact F.Dr
  · exact htτ.le
  · linarith [F.sw, F.wτ]
  · exact F.τs
  · exact fun _ => ⟨g, ⟨F.tg, hgτ⟩, F.free⟩
  · exact F.ηp
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgτ
    have hqt : t < q := F.tg.trans_lt hq1
    refine ⟨hI ⟨by linarith, hτS.le⟩, q, hq2, hI ⟨by linarith, by linarith⟩, ?_, fun v hv => ?_⟩
    · rw [F.eτ]
      exact mem_earlier (hI ⟨by linarith [F.uy, F.yy], by linarith [F.yt]⟩) (by linarith [F.yt])
    · refine h.not_earlier ⟨hqt.le, by linarith⟩ ⟨hv.1, by linarith [hv.2]⟩ ?_
      exact h.out_of_off ⟨hqt.trans hv.1, by linarith [hv.2]⟩ (F.free v ⟨hq1.trans hv.1, hv.2⟩)
  · exact m2
  · exact fun ρ hρ => j1 ρ hρ.2
  · rintro z ⟨hz | hz, hzD⟩
    · rw [c2] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact Or.inr ⟨v, ⟨(F.AD v ⟨F.tg.trans hv.1, hv.2.trans F.τs⟩ hzD).le, hv.2⟩, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hβL hz
      exact Or.inl ⟨v, Ioo_subset_Icc_self (F.LD v hv hzD), rfl⟩
  · rintro z ⟨⟨hz, hzD⟩, hzE⟩
    obtain ⟨v, hv, rfl⟩ := hWE z hz hzE
    exact Or.inr ⟨v, ⟨(F.AD v ⟨hv.1, by linarith [hv.2, F.τs]⟩ hzD).le, by linarith [hv.2]⟩, rfl⟩
  · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact mem_earlier (hyI hv) (by linarith [hv.2, F.sw, F.wτ])
    · by_cases h1 : v ∈ a.I
      · exact mem_earlier h1 hv.2
      · refine absurd (h.path.ord.out (hyI ⟨?_, le_rfl⟩) (hI ⟨by linarith, hτS.le⟩) ⟨by linarith [hv.1], hv.2⟩) h1
        by_contra h2
        have : s - δ < τ := by linarith [F.sw, F.wτ]
        have h3 := F.LD yτ ⟨by linarith [F.uy, F.yy], F.yt.le⟩ (F.lD yτ ⟨F.lτ.le, le_rfl⟩)
        linarith [h3.1, h3.2]
  · exact h.enters ⟨htτ.le, hτS⟩ (union_subset (c2 ▸ (image_mono (Icc_subset_Icc_left F.tg)).trans subset_union_right)
      (hβL.trans subset_union_left))
  · exact fun v hv => hI ⟨by linarith [hv.1], hv.2.trans F.ηS⟩

end

/-- **The landing at a contact after the base.** -/
theorem Past.site_ret (h : Past a u t S) (hs : s ∈ Ioo t S) (hy : y ∈ Icc u t) (hsy : a.pos s = a.pos y) {B : Set ℂ}
    (hB : B ∈ 𝓝 (a.pos s)) (hδ : 0 < δ) (hyδ : y + δ < s - δ) (hyI : Icc (y - δ) (y + δ) ⊆ a.I) :
    ∃ D Γ E j τ η c, Site a u t s y δ D Γ E j τ η c ∧ D ⊆ B := by
  obtain ⟨D, g, w, τ, yg, yτ, η, l, r, F, hDB⟩ := h.exists_frame hs hy hsy hB hδ
  obtain ⟨c1, c2, c3, c4⟩ := F.cut h
  have htτ := F.tτ
  have hηS := F.ηS
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := split_loop h.ut h.contL h.inj h.base F.uy F.yy F.yt
  have b7 : arc (a.pos ∘ seg yg yτ) ⊆ a.pos '' Icc u t := b5 ▸ subset_union_left
  have b8 : arc (per a.pos u t ∘ seg yg (yτ - (t - u))) ⊆ a.pos '' Icc u t := b5 ▸ subset_union_right
  have hSx : IsPreconnected (a.pos '' Ioc τ (s + η)) := isPreconnected_Ioc.image _
    (h.cont.mono fun v hv => ⟨by linarith [hv.1, h.ut], by linarith [hv.2]⟩)
  have hS1 : ∀ v ∈ Ioc τ (s + η), a.pos v ∈ jordanOut (a.pos '' Icc u t) ∨
      ∃ y' ∈ Ioo yτ r, a.pos v = a.pos y' := fun v hv => by
    rcases h.out_or v ⟨by linarith [hv.1], by linarith [hv.2]⟩ with h1 | ⟨y', hy', h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y', F.con v hv y' (Ioo_subset_Icc_self hy') h1, h1⟩
  have hS2 : Disjoint (a.pos '' Ioc τ (s + η)) (arc (a.pos ∘ seg g τ)) := by
    rw [c2, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h1⟩
    have := h.inj' ⟨by linarith [hv'.1, F.tg], by linarith [hv'.2, F.τS]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ h1
    linarith [hv.1, hv'.2]
  have huw : arc (a.pos ∘ seg yg yτ) ∩ arc (a.pos ∘ seg g τ) ⊆ {a.pos yg, a.pos yτ} := by
    rw [c2, inter_comm]; exact (inter_subset_inter_right _ b7).trans c3
  have hvw : arc (per a.pos u t ∘ seg yg (yτ - (t - u))) ∩ arc (a.pos ∘ seg g τ) ⊆ {a.pos yg, a.pos yτ} := by
    rw [c2, inter_comm]; exact (inter_subset_inter_right _ b8).trans c3
  have m0 := F.uy
  have m1 := F.yy
  have m2 := F.yt
  have m3 := F.gl
  have m4 := F.lτ
  have m5 := F.τr
  have m6 := F.rt
  rcases exists_face b1 b2 c1 b4 huw hvw (b5 ▸ c4) hSx (by
    rw [b5]
    rintro _ ⟨v, hv, rfl⟩
    rcases hS1 v hv with h1 | ⟨y', hy', h1⟩
    · exact Or.inl h1
    · rw [h1]; exact Or.inr (b6 y' ⟨hy'.1, hy'.2.trans m6⟩)) hS2 with ⟨E, hE, hEo, hSE⟩ | ⟨E, hE, hEo, hSE⟩
  · -- no later contact: the face at the arc of the loop before the landing point
    rw [b5] at hEo
    obtain ⟨Γ, j, c, hsite⟩ := F.site h (β := a.pos ∘ seg yg yτ) (ε' := (yτ - l) / (yτ - yg)) (d := l - yτ) b1 b7
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      (fun ρ hρ => by
        have : yτ - yg ≠ 0 := by linarith
        simp only [Function.comp_apply, seg]; congr 1; field_simp; ring)
      (fun ρ hρ => by
        have k1 : l < yτ + ρ * (l - yτ) := by nlinarith [hρ.1, hρ.2]
        have k2 : yτ + ρ * (l - yτ) < yτ := by nlinarith [hρ.1, hρ.2]
        exact ⟨⟨by linarith, by linarith⟩, F.lD _ ⟨k1.le, k2.le⟩⟩)
      hE hEo (fun v hv => Or.inl (hSE ⟨v, hv, rfl⟩)) hyI hyδ
    exact ⟨D, Γ, E, j, τ, η, c, hsite, hDB⟩
  · -- the face at the arc of the loop after the landing point
    rw [b5] at hEo
    have hT : 0 < yg - yτ + (t - u) := by linarith
    obtain ⟨Γ, j, c, hsite⟩ := F.site h (β := per a.pos u t ∘ seg yg (yτ - (t - u)))
      (ε' := (r - yτ) / (yg - yτ + (t - u))) (d := r - yτ) b2 b8
      ⟨div_pos (by linarith) hT, (div_lt_one hT).2 (by linarith)⟩
      (fun ρ hρ => by
        have k2 : yτ + ρ * (r - yτ) < r := by nlinarith [hρ.1, hρ.2]
        have e : seg yg (yτ - (t - u)) (1 - ρ * ((r - yτ) / (yg - yτ + (t - u)))) = yτ - (t - u) + ρ * (r - yτ) := by
          have h2 : yg - yτ + (t - u) ≠ 0 := hT.ne'
          have h1 : (r - yτ) / (yg - yτ + (t - u)) * (yg - yτ + (t - u)) = r - yτ := div_mul_cancel₀ _ h2
          unfold seg
          linear_combination ρ * h1
        simp only [Function.comp_apply]
        rw [e, per_of_le h.base (by linarith)]
        congr 1; ring)
      (fun ρ hρ => by
        have k1 : yτ < yτ + ρ * (r - yτ) := by nlinarith [hρ.1, hρ.2]
        have k2 : yτ + ρ * (r - yτ) < r := by nlinarith [hρ.1, hρ.2]
        exact ⟨⟨by linarith, by linarith⟩, F.rD _ ⟨k1.le, k2.le⟩⟩)
      hE hEo (fun v hv => by
        rcases hS1 v hv with h1 | ⟨y', hy', h1⟩
        · refine Or.inl ((hSE ⟨v, hv, rfl⟩).resolve_right fun h2 => ?_)
          exact h1.1 (b8 (arcInt_subset_arc h2))
        · have h2 : 0 < r - yτ := by linarith
          refine Or.inr ⟨(y' - yτ) / (r - yτ), ⟨div_pos (by linarith [hy'.1]) h2, (div_lt_one h2).2 (by linarith [hy'.2])⟩, ?_⟩
          rw [div_mul_cancel₀ _ h2.ne', h1]; congr 1; ring) hyI hyδ
    exact ⟨D, Γ, E, j, τ, η, c, hsite, hDB⟩

end IGBlueprint.Lib.N28_2P5
