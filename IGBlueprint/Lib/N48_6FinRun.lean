import IGBlueprint.Lib.N48_6FinGlu

/-!
# Node 48.6: the path through the lenses

`pth`: the path which follows the wall backwards at the contacts and the chord of each lens between its two ends. `exists_run`: it is a path
with its lenses (`Run`), for any chords which start at the origin and end at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- One lens for each component, with chords. -/
structure Fam (a c : Passage) (T : Set Lens) (B : Lens → Curve) : Prop where
  str : Str a c
  inc : ∀ l ∈ T, l.incident a c
  all : ∀ l : Lens, l.incident a c → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  cpt : ∀ l ∈ T, IsCompact (closure (points l.dom))
  ch : ∀ l ∈ T, Chd (B l)

/-- **The path**, on the clock of the real line. -/
def pth (T : Set Lens) (B : Lens → Curve) (f : ℝ → ℂ) (Z : Set ℝ) (u w : Lens → ℝ) (s : ℝ) : ℂ :=
  unpk (value (can T B f Z u w (1 - Real.sigmoid s)))

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {u w t₀ t₁ : Lens → ℝ} {l : Lens}

theorem one_sub_sig (s : ℝ) : 1 - Real.sigmoid s ∈ Ioo (0:ℝ) 1 := by
  have := sig_mem s; constructor <;> linarith [this.1, this.2]

theorem frac_mem {x y z : ℝ} (h : z ∈ Ioo x y) : (y - z) / (y - x) ∈ Ioo (0:ℝ) 1 ∧ y - (y - z) / (y - x) * (y - x) = z := by
  have hd : 0 < y - x := by linarith [h.1, h.2]
  refine ⟨⟨div_pos (by linarith [h.2]) hd, (div_lt_one hd).2 (by linarith [h.1])⟩, ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']; ring

namespace Fam

variable (H : Fam a c T B)
include H

theorem mem_cl (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : exchange ((B l).run v) ∈ closure half :=
  exch_closure ((H.ch l hl).sub ⟨v, hv, rfl⟩)

theorem lp_pk (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : pt (pk (N48_4Fin.lp B l v)) = l.chart (exchange ((B l).run v)) :=
  (lens_point (H.inc l hl).1 (H.cpt l hl) (H.mem_cl hl hv)).1

theorem lp_cont (hl : l ∈ T) : ContinuousOn (N48_4Fin.lp B l) (Icc 0 1) :=
  (lens_cont (H.inc l hl).1 (H.cpt l hl)).comp
    (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run (B l))).continuousOn fun _ hv => H.mem_cl hl hv

variable (W : Wal a c T a.pos (Con a c) u w)
include W

/-- The path in a lens. -/
theorem can_lp (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    can T B a.pos (Con a c) u w (w l - v * (w l - u l)) = pt (pk (N48_4Fin.lp B l v)) := by
  rw [H.lp_pk hl hv]
  rcases Icc_cases hv with rfl | rfl | h
  · rw [zero_mul, sub_zero, can_wall (W.wZ l hl), ← W.ex l hl, (H.ch l hl).st, N33_1Fin.exchange_zero]; rfl
  · rw [one_mul, sub_sub_cancel, can_wall (W.uZ l hl), ← W.en l hl, (H.ch l hl).fn, N33_1Fin.exchange_pole]; rfl
  · exact can_lens W hl h

/-- The ends of a lens are not at infinity. -/
theorem ends_mem (hl : l ∈ T) : u l ∈ Ioo (0:ℝ) 1 ∧ w l ∈ Ioo (0:ℝ) 1 := by
  have key : ∀ {y : ℝ}, y ∈ Con a c → ∀ {x : Sph}, x ∈ closure half → l.chart x = pt (lineArc a.pos y) → y ∈ Ioo (0:ℝ) 1 := by
    intro y hy x hx e
    have h1 := (lens_point (H.inc l hl).1 (H.cpt l hl) hx).1
    rw [e] at h1
    have h2 : pk (unpack (pt (lineArc a.pos y))) = lineArc a.pos y := OnePoint.coe_injective h1
    exact mem_Ioo_of_Diam (W.Zs hy) (h2 ▸ pk_mem _)
  refine ⟨key (W.uZ l hl) (x := pt 0) ?_ (W.en l hl), key (W.wZ l hl) pole_mem (W.ex l hl)⟩
  have := real_mem 0
  simpa [realPt] using this

theorem can_diam {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : ∃ z : ℂ, can T B a.pos (Con a c) u w y = pt (pk z) := by
  by_cases hZ : y ∈ Con a c
  · exact ⟨a.pos (lt y), by rw [can_wall hZ, lineArc_mid hy]⟩
  · obtain ⟨l, hl, h⟩ := W.gap y (Ioo_subset_Icc_self hy) hZ
    obtain ⟨h1, h2⟩ := frac_mem h
    exact ⟨_, h2 ▸ H.can_lp W hl (Ioo_subset_Icc_self h1)⟩

theorem pk_pth (s : ℝ) : pt (pk (pth T B a.pos (Con a c) u w s)) = can T B a.pos (Con a c) u w (1 - Real.sigmoid s) := by
  obtain ⟨z, hz⟩ := H.can_diam W (one_sub_sig s)
  unfold pth
  rw [hz]; exact congrArg pt (congrArg pk (unpk_pk z))

/-- **The path is continuous in the compactified plane.** -/
theorem can_cont (hC : ∀ l ∈ T, Cof a c l (u l) (w l) (t₀ l) (t₁ l)) (W' : Wal a c T c.pos (Con c a) t₀ t₁) :
    ContinuousOn (fun y => value (can T B a.pos (Con a c) u w y)) (Icc 0 1) := by
  refine glue_cont (f := lineArc a.pos) (Z := Con a c) (T := T) (u := u) (w := w) (lineArc_continuousOn H.str.la) W.Zs W.uZ W.wZ W.free
    W.gap (fun y hy => by simp only [can_wall hy]; rfl) (fun l hl => ?_) fun ε hε => ?_
  · have hd : 0 < w l - u l := sub_pos.2 (W.uw l hl)
    have hm : MapsTo (fun y => (w l - y) / (w l - u l)) (Icc (u l) (w l)) (Icc 0 1) := fun y hy =>
      ⟨div_nonneg (by linarith [hy.2]) hd.le, (div_le_one hd).2 (by linarith [hy.1])⟩
    have h1 : ContinuousOn (fun y => pk (N48_4Fin.lp B l ((w l - y) / (w l - u l)))) (Icc (u l) (w l)) :=
      continuous_pk.comp_continuousOn ((H.lp_cont hl).comp (by fun_prop) hm)
    refine h1.congr fun y hy => ?_
    have h2 := H.can_lp W hl (hm hy)
    simp only at h2
    rw [div_mul_cancel₀ _ hd.ne', sub_sub_cancel] at h2
    show value (can T B a.pos (Con a c) u w y) = _
    rw [h2]; rfl
  · refine (finite_big H.str hC W W' hε).subset fun l hl => ⟨hl.1, fun h => hl.2 fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := frac_mem hy
    have h1 := Ioo_subset_Icc_self h1
    have h3 := H.can_lp W hl.1 h1
    rw [h2] at h3
    have h4 : pt (pk (N48_4Fin.lp B l ((w l - y) / (w l - u l)))) ∈ closure l.room := by
      rw [H.lp_pk hl.1 h1]; exact (H.inc l hl.1).1.2.2.2.1.mapsTo (H.mem_cl hl.1 h1)
    rw [(hC l hl.1).closure_room H.str] at h4
    obtain ⟨x, hx, ex⟩ := h4
    have ex : x = pk (N48_4Fin.lp B l ((w l - y) / (w l - u l))) := OnePoint.coe_injective ex
    rw [ex] at hx
    show dist (value (can T B a.pos (Con a c) u w y)) _ ≤ ε ∧ _
    rw [h3]
    exact ⟨h.1 hx, h.2 hx⟩

/-- **The path with its lenses.** -/
theorem run (hC : ∀ l ∈ T, Cof a c l (u l) (w l) (t₀ l) (t₁ l)) (W' : Wal a c T c.pos (Con c a) t₀ t₁) :
    Run a c T B (fun l v => lt (1 - (w l - v * (w l - u l)))) (pth T B a.pos (Con a c) u w) := by
  have hcan := H.can_cont W hC W'
  have hps := H.pk_pth W
  have hps' : ∀ s, pk (pth T B a.pos (Con a c) u w s) = value (can T B a.pos (Con a c) u w (1 - Real.sigmoid s)) := fun s => by
    rw [← hps s]; rfl
  -- the clock of a lens
  have hin : ∀ l ∈ T, ∀ v ∈ Icc (0:ℝ) 1, 1 - (w l - v * (w l - u l)) ∈ Ioo (0:ℝ) 1 := fun l hl v hv => by
    obtain ⟨h1, h2⟩ := H.ends_mem W hl
    have h3 := W.uw l hl
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hv.1, hv.2]
  have hsg : ∀ l ∈ T, ∀ v ∈ Icc (0:ℝ) 1, 1 - Real.sigmoid (lt (1 - (w l - v * (w l - u l)))) = w l - v * (w l - u l) := fun l hl v hv => by
    rw [sig_lt (hin l hl v hv), sub_sub_cancel]
  have hun : ∀ {l : Lens}, l ∈ T → ∀ {y : ℝ}, y ∈ Ioo (u l) (w l) → ∀ {s : ℝ}, 1 - Real.sigmoid s = y →
      ∃ v ∈ Ioo (0:ℝ) 1, lt (1 - (w l - v * (w l - u l))) = s := fun {l} _ {y} hy {s} hs => by
    obtain ⟨h1, h2⟩ := frac_mem hy
    exact ⟨_, h1, by rw [h2, ← hs, sub_sub_cancel, lt_sig]⟩
  have hsqz : ∀ s, squeeze (pth T B a.pos (Con a c) u w s).re = (value (can T B a.pos (Con a c) u w (1 - Real.sigmoid s))).re := fun s => by
    rw [← hps', pk_re]
  have hlim : ∀ {F : Filter ℝ} {y : ℝ}, y ∈ Icc (0:ℝ) 1 → Tendsto (fun s => 1 - Real.sigmoid s) F (𝓝 y) →
      Tendsto (fun s => squeeze (pth T B a.pos (Con a c) u w s).re) F (𝓝 (value (can T B a.pos (Con a c) u w y)).re) := by
    intro F y hy hF
    have h1 := (hcan y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hF, Eventually.of_forall fun s => Ioo_subset_Icc_self (one_sub_sig s)⟩)
    exact ((Complex.continuous_re.tendsto _).comp h1).congr fun s => (hsqz s).symm
  refine { str := H.str, inc := H.inc, all := H.all, one := H.one, cpt := H.cpt, ch := H.ch, cS := ?_, top := ?_, bot := ?_, mono := ?_,
           cont := ?_, dens := ?_, disj := ?_, path := ?_, cov := ?_ }
  · refine continuousOn_unpk.comp_continuous (f := fun s => value (can T B a.pos (Con a c) u w (1 - Real.sigmoid s))) ?_ fun s => ?_
    · exact hcan.comp_continuous (by fun_prop) fun s => Ioo_subset_Icc_self (one_sub_sig s)
    · rw [← hps']; exact pk_mem _
  · have h1 := hlim (F := atBot) (y := 1) ⟨zero_le_one, le_rfl⟩ (by
      have := (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_sigmoid_atBot
      rwa [sub_zero] at this)
    rw [can_wall W.one, lineArc_one] at h1
    refine tendsto_atTop.2 fun C => ?_
    have h2 : squeeze C < (value (pt 1)).re := by
      show squeeze C < (1:ℂ).re
      rw [Complex.one_re]; exact (abs_lt.1 (abs_squeeze_lt C)).2
    filter_upwards [h1.eventually_const_lt h2] with s hs
    exact (strictMono_squeeze.lt_iff_lt.1 hs).le
  · have h1 := hlim (F := atTop) (y := 0) ⟨le_rfl, zero_le_one⟩ (by
      have := (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_sigmoid_atTop
      rwa [sub_self] at this)
    rw [can_wall W.zero, lineArc_zero] at h1
    refine tendsto_atBot.2 fun C => ?_
    have h2 : (value (pt (-1))).re < squeeze C := by
      show (-1:ℂ).re < squeeze C
      rw [Complex.neg_re, Complex.one_re]; exact (abs_lt.1 (abs_squeeze_lt C)).1
    filter_upwards [h1.eventually_lt_const h2] with s hs
    exact (strictMono_squeeze.lt_iff_lt.1 hs).le
  · intro l hl v hv v' hv' h
    refine lt_strictMono (hin l hl v hv) (hin l hl v' hv') ?_
    nlinarith [W.uw l hl]
  · intro l hl
    exact continuousOn_lt.comp (by fun_prop) fun v hv => hin l hl v hv
  · intro s t hst
    obtain ⟨z, hz, hzZ⟩ := W.thin (1 - Real.sigmoid t) (1 - Real.sigmoid s) (one_sub_sig t).1.le (by linarith [Real.sigmoid_lt hst])
      (one_sub_sig s).2.le
    have hz1 : z ∈ Ioo (0:ℝ) 1 := ⟨(one_sub_sig t).1.trans hz.1, hz.2.trans (one_sub_sig s).2⟩
    have hz2 : 1 - z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz1.2], by linarith [hz1.1]⟩
    obtain ⟨l, hl, h⟩ := W.gap z (Ioo_subset_Icc_self hz1) hzZ
    obtain ⟨v, hv, e⟩ := hun hl h (s := lt (1 - z)) (by rw [sig_lt hz2, sub_sub_cancel])
    refine ⟨l, hl, lt (1 - z), ⟨?_, ?_⟩, v, hv, e⟩
    · rw [← lt_sig s]; exact lt_strictMono (sig_mem s) hz2 (by linarith [hz.2])
    · rw [← lt_sig t]; exact lt_strictMono hz2 (sig_mem t) (by linarith [hz.1])
  · rintro l hl l' hl' ⟨s, ⟨v, hv, e⟩, v', hv', e'⟩
    have h1 := hsg l hl v (Ioo_subset_Icc_self hv)
    have h2 := hsg l' hl' v' (Ioo_subset_Icc_self hv')
    have e : lt (1 - (w l - v * (w l - u l))) = s := e
    have e' : lt (1 - (w l' - v' * (w l' - u l'))) = s := e'
    rw [e] at h1; rw [e'] at h2
    have h3 := W.uw l hl
    have h4 := W.uw l' hl'
    exact W.eq_of_mem hl hl' (y := 1 - Real.sigmoid s) (by rw [h1]; constructor <;> nlinarith [hv.1, hv.2])
      (by rw [h2]; constructor <;> nlinarith [hv'.1, hv'.2])
  · intro l hl v hv
    show unpk (value (can T B a.pos (Con a c) u w (1 - Real.sigmoid (lt (1 - (w l - v * (w l - u l))))))) = _
    rw [hsg l hl v hv, H.can_lp W hl hv]; exact unpk_pk _
  · intro s
    by_cases hZ : 1 - Real.sigmoid s ∈ Con a c
    · right
      obtain ⟨z, hz, e⟩ := W.con _ hZ (one_sub_sig s)
      have : pth T B a.pos (Con a c) u w s = z := by
        unfold pth
        rw [can_wall hZ, e]; exact unpk_pk z
      rwa [this]
    · left
      obtain ⟨l, hl, h⟩ := W.gap _ (Ioo_subset_Icc_self (one_sub_sig s)) hZ
      obtain ⟨v, hv, e⟩ := hun hl h rfl
      exact ⟨l, hl, v, hv, e⟩

/-- The strip path at each time. -/
theorem stp_pth {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : pt (stp (pth T B a.pos (Con a c) u w) t) = can T B a.pos (Con a c) u w (1 - t) := by
  rcases Icc_cases ht with rfl | rfl | h
  · rw [stp_zero, sub_zero, can_wall W.one, lineArc_one]
  · rw [stp_one, sub_self, can_wall W.zero, lineArc_zero]
  · rw [stp_mid _ h, H.pk_pth W, sig_lt h]

end Fam

end IGBlueprint.Lib.N48_6Fin
