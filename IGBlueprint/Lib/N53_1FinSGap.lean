import IGBlueprint.Lib.N53_1FinHTwo
import IGBlueprint.Lib.N53_1FinConTal
import IGBlueprint.Lib.N48_4FinGeo
import IGBlueprint.Lib.N48_4FinDkr

/-!
# Node 53.1, `SideStep`: a half disk on a wall of the band

`wl a c s`: the wall of the side `s` (`right`: the lower line `a`, `left`: the upper line `c`). `Ori s κ I`: the clock `κ` runs with the band on the side `s`:
it is increasing on the lower wall and decreasing on the upper wall. `gap_run`: a half disk in the band with its flat side on a wall has such a clock.
`run_gap`: a half disk with such a clock is in the band. `good_dense`: the points of a wall where this applies are dense.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N48_4Fin (Str deck_neg' deck_cont)

/-- The wall of the side `s`. -/
def wl (a c : Passage) (s : Side) : ℝ → ℂ := s.select c.pos a.pos

/-- The other side. -/
def ot (s : Side) : Side := s.select .right .left

/-- The clock runs with the band on the side `s`. -/
def Ori (s : Side) (κ : ℝ → ℝ) (I : Set ℝ) : Prop := s.select (StrictAntiOn κ I) (StrictMonoOn κ I)

theorem Ori.mono {s : Side} {κ : ℝ → ℝ} {I J : Set ℝ} (h : Ori s κ J) (hs : I ⊆ J) : Ori s κ I := by
  cases s
  · exact StrictAntiOn.mono h hs
  · exact StrictMonoOn.mono h hs

/-- A clock runs in one direction only. -/
theorem Ori.absurd {s : Side} {κ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Ori s κ (Ioo (-δ) δ)) (h' : Ori (ot s) κ (Ioo (-δ) δ)) : False := by
  have m0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have m1 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  cases s
  · exact lt_asymm (StrictAntiOn.lt_iff_gt h m1 m0 |>.2 h2) (StrictMonoOn.lt_iff_lt h' m0 m1 |>.2 h2)
  · exact lt_asymm (StrictMonoOn.lt_iff_lt h m0 m1 |>.2 h2) (StrictAntiOn.lt_iff_gt h' m1 m0 |>.2 h2)

variable {a c : Passage} {F : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ}

theorem hdsub' {r R : ℝ} (h : r ≤ R) : Hd r ⊆ Hd R := fun _ hz => ⟨ball_subset_ball h hz.1, hz.2⟩
theorem hdsub'' {r R : ℝ} (h : r ≤ R) : halfDisk r ⊆ halfDisk R := fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

/-- **A half disk in the band on a wall.** -/
theorem gap_run (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hca : Below c.pos (deck 1 ∘ a.pos)) (hδ : 0 < δ)
    (hFc : ContinuousOn F (Hd δ)) (hFd : DifferentiableOn ℂ F (halfDisk δ)) (hFi : InjOn F (halfDisk δ)) (hm : MapsTo F (halfDisk δ) (Gap a.pos c.pos))
    (s : Side) (hκ : ∀ x : ℝ, |x| < δ → F x = wl a c s (κ x)) (ho : ∀ x : ℝ, |x| < δ → F x ∉ range (wl a c (ot s))) :
    ∃ δ' > 0, δ' ≤ δ ∧ Ori s κ (Ioo (-δ') δ') := by
  obtain ⟨l, hl, hm'⟩ := in_lens ha hc hac hca hδ hFd.continuousOn hm
  have h00 : F 0 = wl a c s (κ 0) := by have := hκ 0 (by simpa using hδ); rwa [Complex.ofReal_zero] at this
  obtain ⟨-, τ, σ, hW⟩ := exists_walls (l := l) ha hc hl.1 hl.2.2
  cases s
  · obtain ⟨y₀, G, R, hR, S, -, hneg⟩ := lens_germ ha hc hac hl hδ hFc hFd hFi hm'
      fun x hx => ⟨Or.inr (hκ x hx ▸ mem_range_self _), fun h => ho x hx h.1⟩
    have hy : y₀ < 0 := hneg (h00 ▸ mem_range_self _)
    refine ⟨R, S.gm.pos, hR, ?_⟩
    have h3 : ∀ x ∈ Ioo (-R) R, κ x = σ (y₀ + (G x).re) := fun x hx => by
      have hx' := abs_lt.2 hx
      have h4 := S.eq x (hd_real hx')
      rw [S.real_eq hx', hW.left _ (S.keep.2 hy x hx'), hκ x (hx'.trans_le hR)] at h4
      exact (hc.inj h4).symm
    intro x hx x' hx' hlt
    rw [h3 x hx, h3 x' hx']
    exact hW.la (S.keep.2 hy x (abs_lt.2 hx)) (S.keep.2 hy x' (abs_lt.2 hx')) (S.incr hx hx' hlt)
  · obtain ⟨y₀, G, R, hR, S, hpos, -⟩ := lens_germ ha hc hac hl hδ hFc hFd hFi hm'
      fun x hx => ⟨Or.inl (hκ x hx ▸ mem_range_self _), fun h => ho x hx h.2⟩
    have hy : 0 < y₀ := hpos (h00 ▸ mem_range_self _)
    refine ⟨R, S.gm.pos, hR, ?_⟩
    have h3 : ∀ x ∈ Ioo (-R) R, κ x = τ (y₀ + (G x).re) := fun x hx => by
      have hx' := abs_lt.2 hx
      have h4 := S.eq x (hd_real hx')
      rw [S.real_eq hx', hW.right _ (S.keep.1 hy x hx'), hκ x (hx'.trans_le hR)] at h4
      exact (ha.inj h4).symm
    intro x hx x' hx' hlt
    rw [h3 x hx, h3 x' hx']
    exact hW.rm (S.keep.1 hy x (abs_lt.2 hx)) (S.keep.1 hy x' (abs_lt.2 hx')) (S.incr hx hx' hlt)

/-- The next sheet of the wall of the side `s`, on the other side of the wall. -/
def nx (a c : Passage) (s : Side) : ℝ → ℂ := s.select (deck 1 ∘ c.pos) (deck (-1) ∘ a.pos)

/-- A line on three lines in order is on the middle one. -/
theorem squeeze {f m g : ℝ → ℂ} (hf : ProperLine f) (hm : ProperLine m) (hg : ProperLine g) (h1 : Below f m) (h2 : Below m g) {z : ℂ}
    (hz : z ∈ range f) (hz' : z ∈ range g) : z ∈ range m := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨t', e⟩ := hz'
  exact mem_range_of_notMem hm (fun h => (range_notMem_sides hf t).1 (h1.2 h)) fun h => (range_notMem_sides hg t').2 (e ▸ h2.1 h)

theorem deck_inv (m : ℤ) (f : ℝ → ℂ) : deck m ∘ (deck (-m) ∘ f) = f := funext fun r => deck_neg' m (f r)
theorem deck_inv' (m : ℤ) (f : ℝ → ℂ) : deck (-m) ∘ (deck m ∘ f) = f := by have := deck_inv (-m) f; rwa [neg_neg] at this

theorem below_self (H : Str a c) : Below a.pos (deck 1 ∘ a.pos) ∧ Below c.pos (deck 1 ∘ c.pos) ∧ Below (deck (-1) ∘ a.pos) a.pos := by
  have h1 := N40_4Fin.below_shift H.la H.lc H.h1 1
  have h2 := N40_4Fin.below_shift H.la (properLine_deck H.la 1) (H.h1.trans H.h2) (-1)
  rw [deck_inv' 1] at h2
  exact ⟨H.h1.trans H.h2, H.h2.trans h1, h2⟩

/-- A line has no arc on its next sheet when it has no arc on the line between. -/
theorem thin_of {f m : ℝ → ℂ} (hf : ProperLine f) (hm : ProperLine m) {k : ℤ} (hd : ProperLine (deck k ∘ f)) (h : ∀ z ∈ range f, z ∈ range (deck k ∘ f) → z ∈ range m)
    (hn : ∀ u v : ℝ, u < v → ¬ f '' Icc u v ⊆ range m) {u v : ℝ} (huv : u < v) : ¬ f '' Icc u v ⊆ range (deck (-k) ∘ f) := fun h1 => by
  obtain ⟨R, hR, hR'⟩ := line_clk hf
  have h2 : ∀ t ∈ Icc u v, ∃ t', f t' = deck k (f t) := fun t ht => by
    obtain ⟨t', e⟩ := h1 (mem_image_of_mem _ ht)
    exact ⟨t', by rw [← e]; exact (deck_neg' k (f t')).symm⟩
  set g : ℝ → ℝ := fun t => R (deck k (f t)) with hg
  have h3 : ∀ t ∈ Icc u v, f (g t) = deck k (f t) := fun t ht => by
    obtain ⟨t', e⟩ := h2 t ht
    show f (R _) = _
    rw [← e, hR']
  have h4 : ContinuousOn g (Icc u v) := hR.comp ((deck_cont k).comp hf.cont).continuousOn fun t ht => by
    obtain ⟨t', e⟩ := h2 t ht; exact ⟨t', e⟩
  have h5 : g u ≠ g v := fun e => huv.ne (by
    have h6 := h3 u ⟨le_rfl, huv.le⟩
    rw [e, h3 v ⟨huv.le, le_rfl⟩] at h6
    exact (hd.inj h6).symm)
  have h6 : uIcc (g u) (g v) ⊆ g '' Icc u v := by
    have := intermediate_value_uIcc (a := u) (b := v) (f := g) (by rwa [uIcc_of_le huv.le])
    rwa [uIcc_of_le huv.le] at this
  refine hn (min (g u) (g v)) (max (g u) (g v)) (min_lt_max.2 h5) ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨t, ht, rfl⟩ := h6 hr
  exact h _ ⟨_, rfl⟩ ⟨t, (h3 t ht).symm⟩

/-- **The good points of a wall are dense.** -/
theorem good_dense (H : Str a c) (s : Side) {u v : ℝ} (huv : u < v) : ∃ t ∈ Ioo u v, wl a c s t ∉ range (wl a c (ot s)) ∧ wl a c s t ∉ range (nx a c s) := by
  have hw : ∀ s, ProperLine (wl a c s) := fun s => by cases s; exacts [H.lc, H.la]
  have hx : ProperLine (nx a c s) := by cases s; exacts [properLine_deck H.lc 1, properLine_deck H.la (-1)]
  have h1 : ∀ u v : ℝ, u < v → ¬ wl a c s '' Icc u v ⊆ range (wl a c (ot s)) := by cases s; exacts [H.nc, H.na]
  have h2 : ∀ u v : ℝ, u < v → ¬ wl a c s '' Icc u v ⊆ range (nx a c s) := fun u v huv => by
    cases s
    · have h3 := thin_of (k := -1) H.lc H.la (properLine_deck H.lc (-1)) (fun z hz hz' => ?_) H.nc huv
      · rwa [neg_neg] at h3
      · have h4 := N40_4Fin.below_shift H.lc (properLine_deck H.la 1) H.h2 (-1)
        rw [deck_inv' 1] at h4
        exact squeeze (properLine_deck H.lc (-1)) H.la H.lc h4 H.h1 hz' hz
    · exact thin_of (k := 1) H.la H.lc (properLine_deck H.la 1) (fun z hz hz' => squeeze H.la H.lc (properLine_deck H.la 1) H.h1 H.h2 hz hz') H.na huv
  obtain ⟨u', hu'⟩ := exists_between huv
  obtain ⟨v', hv'⟩ := exists_between hu'.2
  have h3 := h1 u' v' hv'.1
  rw [image_subset_iff, not_subset] at h3
  obtain ⟨t, ht, h4⟩ := h3
  have o1 : IsOpen {t | wl a c s t ∉ range (wl a c (ot s))} := (N40_4Fin.isClosed_rg (hw _)).isOpen_compl.preimage (hw s).cont
  obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 (o1.inter (isOpen_Ioo (a := u) (b := v))) t ⟨h4, hu'.1.trans_le ht.1, ht.2.trans_lt hv'.2⟩
  have h6 := h2 t (t + ε / 2) (by linarith)
  rw [image_subset_iff, not_subset] at h6
  obtain ⟨r, hr, h7⟩ := h6
  have h8 := h5 (show r ∈ ball t ε by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  exact ⟨r, h8.2, h8.1, h7⟩

/-- **A half disk whose clock runs with the band is in the band.** -/
theorem run_gap (H : Str a c) (hδ : 0 < δ)
    (hFc : ContinuousOn F (Hd δ)) (hFd : DifferentiableOn ℂ F (halfDisk δ)) (hFi : InjOn F (halfDisk δ))
    (s : Side) (hoff : ∀ z ∈ halfDisk δ, F z ∉ range (wl a c s)) (hκ : ∀ x : ℝ, |x| < δ → F x = wl a c s (κ x)) (h1 : F 0 ∉ range (wl a c (ot s))) (h2 : F 0 ∉ range (nx a c s))
    (hor : Ori s κ (Ioo (-δ) δ)) : ∃ δ' > 0, δ' ≤ δ ∧ MapsTo F (halfDisk δ') (Gap a.pos c.pos) := by
  obtain ⟨b1, b2, b3⟩ := below_self H
  have pa := properLine_deck H.la (-1)
  have pc := properLine_deck H.lc 1
  have h0 : (0 : ℂ) ∈ Hd δ := ⟨mem_ball_self hδ, by simp⟩
  have h00 : F 0 = wl a c s (κ 0) := by have := hκ 0 (by simpa using hδ); rwa [Complex.ofReal_zero] at this
  have near : ∀ {O : Set ℂ}, IsOpen O → F 0 ∈ O → ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ z ∈ Hd δ₁, F z ∈ O := fun hO h => by
    obtain ⟨r, hr0, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hFc 0 h0) (hO.mem_nhds h))
    exact ⟨min r δ, lt_min hr0 hδ, min_le_right _ _, fun z hz => h3 ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
  have hdic : ∀ {f : ℝ → ℂ} {δ₁ : ℝ}, ProperLine f → δ₁ ≤ δ → (∀ z ∈ halfDisk δ, F z ∉ range f) → MapsTo F (halfDisk δ₁) (upSet f) ∨ MapsTo F (halfDisk δ₁) (downSet f) := fun {f δ₁} hf hδ₁ h => by
    have h3 := hf.sides'
    have h4 : F '' halfDisk δ₁ ⊆ upSet f ∪ downSet f := by
      rintro _ ⟨z, hz, rfl⟩; rw [h3.2.2.2.1]; exact h z (hdsub'' hδ₁ hz)
    have h5 := ((hd_conv δ₁).isPreconnected.image F (hFd.continuousOn.mono (hdsub'' hδ₁))).subset_or_subset h3.1 h3.2.1 h3.2.2.1 h4
    exact h5.imp (fun h z hz => h ⟨z, hz, rfl⟩) fun h z hz => h ⟨z, hz, rfl⟩
  cases s
  · -- the upper wall
    have h00 : F 0 = c.pos (κ 0) := h00
    have h1 : F 0 ∉ range a.pos := h1
    have h2 : F 0 ∉ range (deck 1 ∘ c.pos) := h2
    have q1 : F 0 ∈ upSet a.pos := by
      by_contra h
      exact h1 (mem_range_of_notMem H.la h (by rw [h00]; exact fun h => (range_notMem_sides H.lc _).2 (H.h1.1 h)))
    have q2 : F 0 ∈ downSet (deck 1 ∘ c.pos) := by
      by_contra h
      exact h2 (mem_range_of_notMem pc (by rw [h00]; exact fun h => (range_notMem_sides H.lc _).1 (b2.2 h)) h)
    obtain ⟨δ₁, hδ₁, hδ₁δ, hnear⟩ := near (H.la.sides'.1.inter pc.sides'.2.1) ⟨q1, q2⟩
    rcases hdic H.lc hδ₁δ hoff with hup | hdn
    · exfalso
      obtain ⟨δ', g1, g2, g3⟩ := gap_run (a := c) (c := ⟨c.I, deck 1 ∘ c.pos, c.arg, c.offset⟩) (κ := κ) H.lc pc b2 (Below.refl _) hδ₁ (hFc.mono (hdsub' hδ₁δ)) (hFd.mono (hdsub'' hδ₁δ))
        (hFi.mono (hdsub'' hδ₁δ)) (fun z hz => ⟨hup hz, (hnear z (hd_sub hz)).2⟩) .right (fun x hx => hκ x (hx.trans_le hδ₁δ))
        fun x hx ⟨t, h⟩ => (range_notMem_sides pc t).2 (by have h : (deck 1 ∘ c.pos) t = F x := h; rw [h]; exact (hnear _ (hd_real hx)).2)
      exact Ori.absurd (s := .left) g1 (hor.mono (Ioo_subset_Ioo (by linarith) (by linarith))) g3
    · exact ⟨δ₁, hδ₁, hδ₁δ, fun z hz => ⟨(hnear z (hd_sub hz)).1, hdn hz⟩⟩
  · -- the lower wall
    have h00 : F 0 = a.pos (κ 0) := h00
    have h1 : F 0 ∉ range c.pos := h1
    have h2 : F 0 ∉ range (deck (-1) ∘ a.pos) := h2
    have q1 : F 0 ∈ downSet c.pos := by
      by_contra h
      exact h1 (mem_range_of_notMem H.lc (by rw [h00]; exact fun h => (range_notMem_sides H.la _).1 (H.h1.2 h)) h)
    have q2 : F 0 ∈ upSet (deck (-1) ∘ a.pos) := by
      by_contra h
      exact h2 (mem_range_of_notMem pa h (by rw [h00]; exact fun h => (range_notMem_sides H.la _).2 (b3.1 h)))
    obtain ⟨δ₁, hδ₁, hδ₁δ, hnear⟩ := near (H.lc.sides'.2.1.inter pa.sides'.1) ⟨q1, q2⟩
    rcases hdic H.la hδ₁δ hoff with hup | hdn
    · exact ⟨δ₁, hδ₁, hδ₁δ, fun z hz => ⟨hup hz, (hnear z (hd_sub hz)).1⟩⟩
    · exfalso
      obtain ⟨δ', g1, g2, g3⟩ := gap_run (a := ⟨a.I, deck (-1) ∘ a.pos, a.arg, a.offset⟩) (c := a) (κ := κ) pa H.la b3 (by rw [deck_inv 1]; exact Below.refl _) hδ₁
        (hFc.mono (hdsub' hδ₁δ)) (hFd.mono (hdsub'' hδ₁δ)) (hFi.mono (hdsub'' hδ₁δ)) (fun z hz => ⟨(hnear z (hd_sub hz)).2, hdn hz⟩) .left (fun x hx => hκ x (hx.trans_le hδ₁δ))
        fun x hx ⟨t, h⟩ => (range_notMem_sides pa t).1 (by have h : (deck (-1) ∘ a.pos) t = F x := h; rw [h]; exact (hnear _ (hd_real hx)).2)
      exact Ori.absurd (s := .right) g1 (hor.mono (Ioo_subset_Ioo (by linarith) (by linarith))) g3

end IGBlueprint.Lib.N53_1Fin
