import IGBlueprint.Lib.N62_6FinFlo
import IGBlueprint.Lib.N62_6FinBal
import IGBlueprint.Lib.N62_6FinInn

/-!
# Node 62.6: the line of the frame follows the line of the half-plane

`Steps62`: what is used about one sample. `frame_follow`: as long as the line `c` of `g` from the root `ξ` stays in the frame, its image runs along
the line `L` of `h` from the root `v = F ξ`. The line `V` with constant data runs along `L` in `B`; it is used at the genuine contacts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts)
open IGBlueprint.Lib.N65_1Fin (Agr)

/-- The closed part of the frame. -/
def shut (O : Set ℂ) : Set Sph := pt '' ({z | 0 ≤ z.im} ∩ O)

/-- The image of the rooted line in the half-plane. -/
def img (Ψ : SphereMap) (ξ : ℝ) (c : Curve) : ℝ → Sph := (Ψ ∘ translate (ξ:ℂ)) ∘ c.run

variable {k φ : ℝ} {Ψ : SphereMap} {F : ℂ → ℂ} {A : ℂ → ℝ} {O B : Set ℂ} {σ : Side} {g h h' : HField}

/-- One agreement of `γ` and `L` goes on after the time `s`. -/
def Goon (γ : ℝ → Sph) (L : Curve) (s : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, Lk γ L.run 0 0 s t → ∃ s' ∈ Ioo s 1, ∃ t' ∈ Ioo t 1, Lk γ L.run s t s' t'

/-- What is used about the sample. -/
structure Steps62 (k φ : ℝ) (Ψ : SphereMap) (F : ℂ → ℂ) (O B : Set ℂ) (σ : Side) (b d e : Steps) (g h h' : HField) (U : Set (Word × (Curve × HField)))
    (ξ v : ℝ) : Prop where
  root : (ξ:ℂ) ∈ O
  side : 0 < σ.sign * ξ
  eq : v = (F ξ).re
  opB : IsOpen B
  maps : MapsTo F ({z | 0 ≤ z.im} ∩ O) B
  agr : Agr B h h'
  tog : Together B (d.line k v φ h) (e.line k v φ h')
  simpleL : (d.line k v φ h).Simple
  good : Good (chd b k ξ φ g)
  good' : Good (chd e k v φ h')
  mg : (b.word k ξ φ, (chd b k ξ φ g, mvf k ξ φ g)) ∈ U
  mh : (e.word k v φ, (chd e k v φ h', mvf k v φ h')) ∈ U
  ord : ∀ y : ℝ, (y:ℂ) ∈ O → 0 < σ.sign * y → y ≠ ξ → (y < ξ → (F y).re < v) ∧ (ξ < y → v < (F y).re)
  dense : ∀ a b' : ℝ, a < b' → Ioo a b' ⊆ {x | (x:ℂ) ∈ O ∧ 0 < σ.sign * x} → ∃ x ∈ Ioo a b', x ≠ ξ → (F x).re ≠ v →
      Pair ξ x (chd b k ξ φ g) ((b.line k x φ g).map (translate (-(ξ:ℂ)))) ∧ Pair v (F x).re (chd e k v φ h') ((e.line k (F x).re φ h').map (translate (-(v:ℂ)))) ∧
      (b.word k x φ, (chd b k x φ g, mvf k x φ g)) ∈ U ∧ (e.word k (F x).re φ, (chd e k (F x).re φ h', mvf k (F x).re φ h')) ∈ U
  r1 : Rgt (chd b k ξ φ g) fun x => ((ξ + x : ℝ):ℂ) ∈ O ∧ 0 < σ.sign * (ξ + x)
  r2 : Rgt (chd e k v φ h') fun x => ∃ y : ℝ, (y:ℂ) ∈ O ∧ 0 < σ.sign * y ∧ v + x = (F y).re
  noroot : ∀ s ∈ Ioo (0:ℝ) 1, (chd b k ξ φ g).run s ≠ realPt 0
  inner : ∀ s ∈ Ioo (0:ℝ) 1, (∀ r ∈ Icc 0 s, translate (ξ:ℂ) ((chd b k ξ φ g).run r) ∈ shut O) → translate (ξ:ℂ) ((chd b k ξ φ g).run s) ∈ pt '' (H ∩ O) →
    Goon (img Ψ ξ (chd b k ξ φ g)) (d.line k v φ h) s
  wall : ∀ s ∈ Ioo (0:ℝ) 1, (∀ r ∈ Icc 0 s, translate (ξ:ℂ) ((chd b k ξ φ g).run r) ∈ shut O) → ∀ y : ℝ, (y:ℂ) ∈ O → σ.sign * y < 0 →
    translate (ξ:ℂ) ((chd b k ξ φ g).run s) = realPt y → Goon (img Ψ ξ (chd b k ξ φ g)) (d.line k v φ h) s

namespace Frame

/-- The frame map on the sphere is continuous and injective on the closed part of the frame. -/
theorem sphere (Fr : Frame k Ψ F A O σ g h) : ContinuousOn Ψ (shut O) ∧ InjOn Ψ (shut O) ∧ ∀ p ∈ shut O, Ψ p ≠ pole := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun p => pt (F (value p))) (shut O) := by
      refine OnePoint.continuous_coe.comp_continuousOn (Fr.cont.comp (t := {z : ℂ | 0 ≤ z.im} ∩ O) ?_ ?_)
      · rintro _ ⟨w, hw, rfl⟩
        exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
      · rintro _ ⟨w, hw, rfl⟩; exact hw
    refine h1.congr ?_
    rintro _ ⟨w, hw, rfl⟩; exact Fr.val w hw.2 hw.1
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
    rw [Fr.val w hw.2 hw.1, Fr.val w' hw'.2 hw'.1] at e
    rw [Fr.inj hw hw' (OnePoint.coe_injective e)]
  · rintro _ ⟨w, hw, rfl⟩
    rw [Fr.val w hw.2 hw.1]; exact OnePoint.coe_ne_infty _

theorem img_cont (Fr : Frame k Ψ F A O σ g h) {c : Curve} {ξ S : ℝ} (hin : ∀ r ∈ Icc 0 S, translate (ξ:ℂ) (c.run r) ∈ shut O) :
    ContinuousOn (img Ψ ξ c) (Icc 0 S) :=
  Fr.sphere.1.comp ((N5_2.continuous_translate _).comp (run_c c)).continuousOn hin

theorem img_inj (Fr : Frame k Ψ F A O σ g h) {c : Curve} (hc : c.Simple) {ξ S : ℝ} (hS : S ≤ 1) (hin : ∀ r ∈ Icc 0 S, translate (ξ:ℂ) (c.run r) ∈ shut O) :
    InjOn (img Ψ ξ c) (Icc 0 S) :=
  Fr.sphere.2.1.comp ((N5_2L.translate_injective _).injOn.comp (hc.mono (Icc_subset_Icc le_rfl hS)) (mapsTo_univ _ _)) hin

end Frame

/-- An agreement up to a later time can be cut at `S`, also if `γ` is only known up to `S`. -/
theorem frame_cut {γ δ : ℝ → Sph} {S e' u : ℝ} (cγ : ContinuousOn γ (Icc 0 S)) (iγ : InjOn γ (Icc 0 S)) (hS : 0 < S) (h4 : S ≤ e')
    (cδ : ContinuousOn δ (Icc 0 1)) (iδ : InjOn δ (Icc 0 1)) (hu : u < 1) (h2 : Lk γ δ 0 0 e' u) : Upto γ δ S := by
  have i2 : InjOn δ (Icc 0 u) := iδ.mono (Icc_subset_Icc le_rfl hu.le)
  have hin' : ∀ r ∈ Icc 0 S, γ r ∈ δ '' Icc 0 u := fun r hr => by rw [← h2.image]; exact ⟨r, ⟨hr.1, hr.2.trans h4⟩, rfl⟩
  set ρ := Function.invFunOn δ (Icc 0 u) with hρ
  have hρc := cont_invFunOn isCompact_Icc (cδ.mono (Icc_subset_Icc le_rfl hu.le)) i2
  have q1 : ∀ r ∈ Icc 0 S, ρ (γ r) ∈ Icc 0 u ∧ δ (ρ (γ r)) = γ r := fun r hr =>
    ⟨Function.invFunOn_mem (hin' r hr), Function.invFunOn_eq (hin' r hr)⟩
  have q2 : ContinuousOn (fun r => ρ (γ r)) (Icc 0 S) := hρc.comp cγ hin'
  have q3 : InjOn (fun r => ρ (γ r)) (Icc 0 S) := fun a ha b hb e => iγ ha hb (by rw [← (q1 a ha).2, ← (q1 b hb).2]; exact congrArg δ e)
  have hz : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have q0 : ρ (γ 0) = 0 := i2 (q1 0 hz).1 ⟨le_rfl, h2.let_⟩ ((q1 0 hz).2.trans h2.bot)
  have q4 : StrictMonoOn (fun r => ρ (γ r)) (Icc 0 S) := by
    rcases q2.strictMonoOn_of_injOn_Icc' hS.le q3 with h | h
    · exact h
    · exfalso
      have := h hz hSS hS
      simp only [q0] at this
      exact absurd (q1 S hSS).1.1 (not_le.2 this)
  have h6 := lk_of_time (γ := γ) (δ := δ) hS.le q2 q4.monotoneOn fun r hr => (q1 r hr).2
  rw [q0] at h6
  exact ⟨_, (q1 S hSS).1.2.trans_lt hu, h6⟩

/-- **The line of the frame follows the line of the half-plane.** -/
theorem frame_follow {U : Set (Word × (Curve × HField))} (hU : Marked k U) (Fr : Frame k Ψ F A O σ g h) {b d e : Steps} {ξ v : ℝ}
    (St : Steps62 k φ Ψ F O B σ b d e g h h' U ξ v) {S : ℝ} (hS : S ∈ Ioo (0:ℝ) 1)
    (hin : ∀ r ∈ Icc 0 S, translate (ξ:ℂ) ((chd b k ξ φ g).run r) ∈ shut O) :
    Upto (img Ψ ξ (chd b k ξ φ g)) (d.line k v φ h).run S := by
  set c := chd b k ξ φ g with hc
  set V := e.line k v φ h' with hV
  set L := d.line k v φ h with hL
  set γ := img Ψ ξ c with hγ
  have Fr' : Frame k Ψ F A O σ g h' := Fr.agr St.opB St.agr fun z hz => St.maps ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
  have cγ := Fr.img_cont (ξ := ξ) (c := c) hin
  have iγ := Fr.img_inj (ξ := ξ) St.good.1 hS.2.le hin
  have hVs : V.Simple := simple_trn St.good'.1 _
  obtain ⟨κ, hκ⟩ := exists_mv St.good'.1 (v:ℂ)
  obtain ⟨κ', hκ'⟩ := exists_mv' St.good'.1 v
  have hV1 : V.run 1 = pole := by
    have h1 := hκ.run 1 h11
    rw [hκ.one, show (chd e k v φ h').run 1 = pole from St.good'.2.2.1] at h1
    exact h1
  have hfin : ∀ s ∈ Icc 0 S, γ s ≠ pole := fun s hs => Fr.sphere.2.2 _ (hin s hs)
  have hB : ∀ s ∈ Icc 0 S, γ '' Icc 0 s ⊆ pt '' B := by
    rintro s hs _ ⟨r, hr, rfl⟩
    obtain ⟨w, hw, e1⟩ := hin r ⟨hr.1, hr.2.trans hs.2⟩
    refine ⟨F w, St.maps hw, ?_⟩
    show pt (F w) = Ψ (translate (ξ:ℂ) (c.run r))
    rw [← e1, Fr.val w hw.2 hw.1]
  have hex : ∀ s ∈ Icc 0 S, (Upto γ L.run s ↔ Upto γ V.run s) := fun s hs => St.tog.upto (hB s hs)
  have hpos : ∀ s ∈ Ioo 0 S, ∀ t, Lk γ L.run 0 0 s t → 0 < t := fun s hs t hl => by
    refine lt_of_le_of_ne hl.let_ fun e1 => hs.1.ne' (iγ ⟨hs.1.le, hs.2.le⟩ ⟨le_rfl, hS.1.le⟩ ?_)
    show γ s = γ 0
    rw [hl.top, hl.bot, ← e1]
  -- a step for `L` is a step for `V`
  have conv : ∀ s ∈ Ioo 0 S, Goon γ L s → Upto γ V.run s → ∃ s' ∈ Ioc s S, Upto γ V.run s' := by
    intro s hs hg hu
    obtain ⟨t, ht, hl⟩ := (hex s ⟨hs.1.le, hs.2.le⟩).2 hu
    obtain ⟨s', hs', t', ht', h1⟩ := hg t ⟨hpos s hs t hl, ht⟩ hl
    have h2 := hl.trans h1
    set s'' := min s' S with hs''
    have h3 : s'' ∈ Icc 0 S := ⟨le_min (hs.1.le.trans hs'.1.le) hS.1.le, min_le_right _ _⟩
    refine ⟨s'', ⟨lt_min hs'.1 hs.2, h3.2⟩, (hex s'' h3).1 ?_⟩
    rcases le_total s' S with h4 | h4
    · rw [hs'', min_eq_left h4]; exact ⟨t', ht'.2, h2⟩
    · rw [hs'', min_eq_right h4]
      exact frame_cut cγ iγ hS.1 h4 (run_c L).continuousOn St.simpleL ht'.2 h2
  rw [hex S ⟨hS.1.le, le_rfl⟩]
  refine follow_steps hS.1 cγ iγ (run_c V).continuousOn hVs (fun s hs => by rw [hV1]; exact (hfin s ⟨hs.1.le, hs.2⟩).symm) ?_ fun s hs hu => ?_
  · -- the start
    obtain ⟨R, hR, hb, hsg⟩ := Fr.room St.root St.side
    have hK := keeps_abs (φ := φ) hU Fr' hR hb hsg (b := b) (d := e) (ξ := ξ) (v := v) (by rw [sub_self, abs_zero]; positivity) St.eq St.mg St.mh (by
      rw [show (e.line k v φ h').run 1 = pole from hV1]; rintro ⟨w, -, e2⟩; exact OnePoint.coe_ne_infty _ e2)
    set X := b.line k ξ φ g with hX
    obtain ⟨κ₂, hκ₂⟩ := exists_mv St.good.1 (ξ:ℂ)
    have hX0 : X.run 0 = realPt ξ := by
      have h1 := hκ₂.run 0 h01
      rw [hκ₂.zero, show (chd b k ξ φ g).run 0 = pt 0 from St.good.2.1] at h1
      refine h1.trans ?_
      show pt (0 + (ξ:ℂ)) = pt (ξ:ℂ)
      rw [zero_add]
    have hup : ∀ s ∈ Icc (0:ℝ) 1, X.run s ∈ closure half := fun s hs => by
      obtain ⟨u, hu, rfl⟩ := hκ₂.surj hs
      show ((chd b k ξ φ g).map (translate (ξ:ℂ))).run (κ₂ u) ∈ _
      rw [hκ₂.run u hu]
      exact N5_2L.translate_closure (Complex.ofReal_im ξ) (St.good.2.2.2 ⟨u, hu, rfl⟩)
    obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ s ∈ Icc (0:ℝ) 1, s < ε → X.run s ∈ pt '' hdat ξ (9/10*R) := by
      have h2 := hdat_nhds (y := ξ) (ρ := 9/10*R) (by linarith)
      rw [← hX0] at h2
      have h3 : Tendsto X.run (𝓝[Icc 0 1] 0) (𝓝[closure half] (X.run 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨(run_c X).continuousAt.continuousWithinAt, eventually_mem_nhdsWithin.mono hup⟩
      obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3 h2)
      exact ⟨ε, hε, fun s hs hs' => h4 ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]; exact hs', hs⟩⟩
    set r := min (ε/2) (1/2) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨q, hq, h2⟩ := hK r ⟨hr0.le, hr1⟩ (by
      rintro _ ⟨s, hs, rfl⟩; exact h1 s ⟨hs.1, hs.2.trans hr1.le⟩ (hs.2.trans_lt hrε))
    obtain ⟨u, hu, hur⟩ := hκ₂.surj (show r ∈ Icc (0:ℝ) 1 from ⟨hr0.le, hr1.le⟩)
    refine ⟨u, (hκ₂.pos hu).1 (by rw [hur]; exact hr0), q, hq, ?_⟩
    have h3 := hκ₂.lkL (g := Ψ) (γ := V.run) (t₀ := 0) (t₁ := q) h01 hu
    rw [hκ₂.zero, hur] at h3
    exact h3.1 h2
  · have hs1 : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans hS.2⟩
    have hins : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) (c.run r) ∈ shut O := fun r hr => hin r ⟨hr.1, hr.2.trans hs.2.le⟩
    obtain ⟨w, hw, e1⟩ := hins s ⟨hs.1.le, le_rfl⟩
    rcases (show (0:ℝ) ≤ w.im from hw.1).eq_or_lt with h0 | h0
    · obtain ⟨y, rfl⟩ : ∃ y : ℝ, w = (y:ℂ) := ⟨w.re, Complex.ext (by simp) (by simpa using h0.symm)⟩
      rcases lt_trichotomy (σ.sign * y) 0 with h1 | h1 | h1
      · exact conv s hs (St.wall s hs1 hins y hw.2 h1 e1.symm) hu
      · exfalso
        have : y = 0 := by cases σ <;> simp only [Side.sign] at h1 <;> linarith
        rw [this, Complex.ofReal_zero] at hw; exact Fr.off hw.2
      · -- a genuine contact
        have hsy : c.run s = realPt (y - ξ) := by rw [← trn_real', show realPt y = pt (y:ℂ) from rfl, e1, trn_back]
        have hyξ : y ≠ ξ := fun e2 => St.noroot s hs1 (by rw [show (chd b k ξ φ g).run s = _ from hsy, e2, sub_self])
        obtain ⟨t, ht, hl⟩ := hκ'.upto hu
        have ht0 : 0 < t := by
          refine lt_of_le_of_ne hl.let_ fun e2 => hs.1.ne' (iγ ⟨hs.1.le, hs.2.le⟩ ⟨le_rfl, hS.1.le⟩ (N5_2L.translate_injective (-(v:ℂ)) ?_))
          exact hl.top.trans ((congrArg _ e2.symm).trans hl.bot.symm)
        obtain ⟨e', he', v', hv', h2⟩ := frame_genuine hU Fr' St.good St.good' hs1 ⟨ht0, ht⟩ hsy hw.2 h1 hyξ (St.ord y hw.2 h1 hyξ) hins hl
          St.dense St.r1 St.r2
        have h3 : Upto (translate (-(v:ℂ)) ∘ γ) (chd e k v φ h').run e' := ⟨v', hv', hl.trans h2⟩
        have h4 := hκ.upto h3
        have h5 : translate (v:ℂ) ∘ translate (-(v:ℂ)) ∘ γ = γ := funext fun p => trn_forth _ _
        rw [h5] at h4
        rcases le_total e' S with h6 | h6
        · exact ⟨e', ⟨he'.1, h6⟩, h4⟩
        · refine ⟨S, ⟨hs.2, le_rfl⟩, ?_⟩
          obtain ⟨u, hu', h7⟩ := h4
          exact frame_cut cγ iγ hS.1 h6 (run_c V).continuousOn hVs hu' h7
    · exact conv s hs (St.inner s hs1 hins ⟨w, ⟨h0, hw.2⟩, e1⟩) hu

end IGBlueprint.Lib.N62_6Fin
