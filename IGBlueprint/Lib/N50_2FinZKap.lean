import IGBlueprint.Lib.N50_2FinZGlu
import IGBlueprint.Lib.N50_2FinZNst
import IGBlueprint.Lib.N50_2FinLev

/-!
# Node 50.2, step `LastStep`: the clock after the level of `z`

`clk_two`: after the time of the label `z` the component of the target `u` in the complement of the past is read from the projection of the filling of
the upper disk to its target. This gives a clock with the start value `s₀`; at a time of increase the contour is on the projected path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis rm rm_sub rm_anti rm_enter usr usr_mem usr_inv inv_usr usr_lt usr_cont tm exists_cell isClosed_past)

local notation "I" => unitInterval

variable {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {β : Curve} {Q : ℝ → ℝ}

theorem clk_cont : ContinuousOn clk (Iio 1) := fun x hx => by
  have : 1 - x ≠ 0 := by have : x < 1 := hx; linarith
  exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) this).continuousWithinAt

theorem clk_inj {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) : clk x = clk y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (clk_lt hx.1 h1 hy.2).ne
  · exact h1
  · exact absurd h.symm (clk_lt hy.1 h1 hx.2).ne

theorem clk_usr {s : ℝ} (h : 0 ≤ s) : clk (usr s) = s := usr_inv h

/-- If the contour does not enter the component for a while, the component does not change. -/
theorem still {c : Contour} {u : ℂ} {T t : ℝ} (hT : T ≤ t) (hu : u ∉ c.η '' Iic t) (h : ∀ r, T < r → r ≤ t → c.η r ∉ rm c u T) :
    rm c u t = rm c u T := by
  rcases hT.eq_or_lt with rfl | hT
  · rfl
  by_contra hne
  obtain ⟨r, r1, r2, r3⟩ := rm_enter hT hu hne
  exact h r r1 r2 r3

/-- **The clock after the level of `z`.** -/
theorem clk_two (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (hwin : points (d.C.window d.z) = rm d.c d.u (d.c.through d.z)) {g : I → I}
    (N : Lnk (upF d) d.inC (fw d.c d.z) (vis d.C d.z) g) (P : Prj (upF d) β (pt d.q) ((upF d).firstTime {pt d.q}) Q) (s₀ : ℝ) :
    d.c.through d.z < d.c.through d.u ∧ ∃ α : ℝ → ℝ, LvP d.c d.u (Ico (d.c.through d.z) (d.c.through d.u)) (Ici s₀) α ∧ α (d.c.through d.z) = s₀ ∧
      ∀ t, d.c.through d.z < t → t < d.c.through d.u →
        (¬∃ x y, d.c.through d.z ≤ x ∧ x < t ∧ t < y ∧ y < d.c.through d.u ∧ α x = α y) →
        ∃ r : ℝ, 0 ≤ r ∧ α t = s₀ + r ∧ d.inC (β.run (usr r)) = pt (d.c.η t) := by
  set T := d.c.through d.z with hTd
  set Tu := d.c.through d.u with hTud
  set A := upF d with hA
  set τ := A.firstTime {pt d.q} with hτ
  have hτI : τ ∈ I := ⟨P.pos.le, P.le⟩
  have hη : ∀ t, d.c.η t = d.u ↔ t = Tu := fun t => by
    have := N36_2Fin.eta_iff M.geo b t; rwa [M.u] at this
  have hun : ∀ {t}, t < Tu → d.u ∉ d.c.η '' Iic t := fun {t} ht => by
    rintro ⟨x, hx, e⟩
    exact absurd ((hη x).1 e ▸ hx : Tu ≤ t) (not_le.2 ht)
  have hus : ∀ {t}, t < Tu → d.u ∈ rm d.c d.u t := fun ht => mem_connectedComponentIn (hun ht)
  -- the clock `g`
  set g' : ℝ → ℝ := fun v => g (projIcc 0 1 zero_le_one v) with hg'
  have e2 : ∀ {x : ℝ} (hx : x ∈ I), g' x = g ⟨x, hx⟩ := fun hx => by
    show ((g (projIcc 0 1 zero_le_one _) : I) : ℝ) = _; rw [projIcc_of_mem _ hx]
  have hvI : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) τ → x ∈ I := fun hx => ⟨hx.1, hx.2.trans P.le⟩
  have hgI : ∀ x, g' x ∈ I := fun x => (g _).2
  have hgs : StrictMonoOn g' (Icc 0 τ) := fun x hx y hy hxy => by
    rw [e2 (hvI hx), e2 (hvI hy)]; exact N.mono (show (⟨x, hvI hx⟩ : I) < ⟨y, hvI hy⟩ from hxy)
  have hrun : ∀ {x : ℝ}, x ∈ I → d.inC (A.run x) = fw d.c d.z (g' x) := fun {x} hx => by rw [e2 hx]; exact N.eq ⟨x, hx⟩
  have hgτ : g' τ < 1 ∧ tm d.c d.z (g' τ) = Tu := by
    have h1 := hrun hτI
    rw [P.at_, S.q_eq] at h1
    have h2 : g' τ < 1 := lt_of_le_of_ne (hgI τ).2 fun h => by
      rw [h, N36_2Fin.fw_one] at h1; exact OnePoint.coe_ne_infty _ h1
    refine ⟨h2, ?_⟩
    rw [N36_2Fin.fw_lt h2] at h1
    exact (hη _).1 (OnePoint.coe_injective h1).symm
  have h0τ : (0:ℝ) ∈ Icc (0:ℝ) τ := ⟨le_rfl, P.pos.le⟩
  have hττ : τ ∈ Icc (0:ℝ) τ := ⟨P.pos.le, le_rfl⟩
  have Mg : Mon g' 0 τ (g' 0) (g' τ) :=
    Mon.of_cont hgs.monotoneOn (continuous_subtype_val.comp (N.cont.comp continuous_projIcc)).continuousOn P.pos.le
  obtain ⟨κ, Mκ, hκs, hκ⟩ := Mg.inv hgs
  have hgκ : ∀ {y}, y ∈ Icc (g' 0) (g' τ) → g' (κ y) = y := fun hy => by
    obtain ⟨x, hx, rfl⟩ := Mg.surj _ hy; rw [hκ x hx]
  have hg1 : ∀ {v}, v ∈ Icc (0:ℝ) τ → g' v < 1 := fun hv => (hgs.monotoneOn hv hττ hv.2).trans_lt hgτ.1
  have htm : ∀ {v}, tm d.c d.z (g' v) = T + clk (g' v) := rfl
  have htmT : ∀ {v}, v ∈ Icc (0:ℝ) τ → T ≤ tm d.c d.z (g' v) := fun {v} hv => by
    rw [htm]; exact le_add_of_nonneg_right (clk_nonneg (hgI v).1 (hg1 hv))
  have htmlt : ∀ {v v'}, v ∈ Icc (0:ℝ) τ → v' ∈ Icc (0:ℝ) τ → v < v' → tm d.c d.z (g' v) < tm d.c d.z (g' v') := fun {v v'} hv hv' h => by
    rw [htm, htm]; exact add_lt_add_right (clk_lt (hgI v).1 (hgs hv hv' h) (hg1 hv')) T
  have htmu : ∀ {v}, v ∈ Ico (0:ℝ) τ → tm d.c d.z (g' v) < Tu := fun {v} hv => by
    rw [← hgτ.2]; exact htmlt ⟨hv.1, hv.2.le⟩ hττ hv.2
  have hTT : T < Tu := (htmT h0τ).trans_lt (htmu ⟨le_rfl, P.pos⟩)
  refine ⟨hTT, ?_⟩
  -- the values of `Q`
  have hQI : ∀ {v}, v ∈ Icc (0:ℝ) τ → Q v ∈ I := fun hv => P.mapsQ hv
  have hsur : ∀ y ∈ I, ∃ t ∈ Icc (0:ℝ) τ, Q t = y := fun y hy => by rw [← P.img] at hy; exact hy
  have hQ1 : Q τ = 1 := by
    obtain ⟨t, ht, e⟩ := hsur 1 ⟨zero_le_one, le_rfl⟩
    exact le_antisymm (hQI hττ).2 (e ▸ P.mono ht hττ ht.2)
  have hQ0 : Q 0 = 0 := by
    obtain ⟨t, ht, e⟩ := hsur 0 ⟨le_rfl, zero_le_one⟩
    exact le_antisymm (e ▸ P.mono h0τ ht ht.1) (hQI h0τ).1
  have hpq : pt d.q ∈ closure half := subset_closure ⟨_, S.q_mem, rfl⟩
  have hQlt : ∀ {v}, v ∈ Ico (0:ℝ) τ → Q v < 1 := fun {v} hv => by
    have hv' : v ∈ Icc (0:ℝ) τ := ⟨hv.1, hv.2.le⟩
    refine lt_of_le_of_ne (hQI hv').2 fun h => ?_
    have h2 := (P.inj v hv' τ hττ).1 (h.trans hQ1.symm)
    rw [N36_2Fin.sv_empty (C := Past A τ) ⟨τ, ⟨P.pos.le, le_rfl⟩, P.at_⟩] at h2
    exact (exists_cell (isClosed_past A v) hpq (P.not_mem hv.2)).nonempty.ne_empty h2
  -- the survivors in the upper disk
  have hC : IsUniformization d.inC half (vis d.C d.z) := by
    have := (N36_2Fin.disk_data M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)).1.1
    rw [M.z] at this; exact this
  have svC : ∀ {x : ℝ} (hx : x ∈ Ico (0:ℝ) τ), ∀ p ∈ half, ∀ v, d.inC p = pt v → (p ∈ Sv (Past A x) (pt d.q) ↔ v ∈ rm d.c d.u (tm d.c d.z (g' x))) :=
    fun {x} hx p hp v hv => by
    have hx' : x ∈ I := hvI ⟨hx.1, hx.2.le⟩
    have h1 : (d.C.traversalOf (q a) (d.c.side (q a) .right)) = A := by rw [M.z]
    have K1 : Lnk (N36_2Fin.tvl d.c q a d.C) (d.C.chartAt (q a)) (fw d.c (q a)) (vis d.C (q a)) g := by
      show Lnk (d.C.traversalOf (q a) (d.c.side (q a) .right)) _ _ _ _
      rw [M.z]; exact N
    have h2 := N36_2Fin.sv_disk (c := d.c) (q := q) (i := a) (l := d.C) (u := d.u) (y := d.q) K1 (by rw [M.z]; exact hC) (by rw [M.z]; exact hwin)
      ⟨S.q_mem, by rw [M.z]; exact S.q_eq⟩ (s := ⟨x, hx'⟩) (by rw [← e2 hx']; exact hg1 ⟨hx.1, hx.2.le⟩)
      (by rw [M.z, ← e2 hx']; exact hus (htmu hx)) hp (w := v) (by rw [M.z]; exact hv)
    rw [show N36_2Fin.tvl d.c q a d.C = A from h1, M.z, ← e2 hx'] at h2
    exact h2
  have hsvh : ∀ {D : Set Sph} {y : Sph}, IsClosed D → y ∈ closure half → y ∉ D → Sv D y ⊆ half := fun h1 h2 h3 p hp =>
    ((exists_cell h1 h2 h3).sub hp).1
  have hpC : ∀ p ∈ half, ∃ v, d.inC p = pt v := fun p hp => by
    obtain ⟨v, -, e⟩ := hC.2.2.1.mapsTo hp; exact ⟨v, e.symm⟩
  have hrC : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) τ → rm d.c d.u (tm d.c d.z (g' x)) ⊆ points (d.C.window d.z) := fun hx => by
    rw [hwin]; exact rm_anti _ (htmT hx)
  have rmQ : ∀ {x y : ℝ}, x ∈ Ico (0:ℝ) τ → y ∈ Ico (0:ℝ) τ →
      (Q x = Q y ↔ rm d.c d.u (tm d.c d.z (g' x)) = rm d.c d.u (tm d.c d.z (g' y))) := fun {x y} hx hy => by
    have hx' : x ∈ Icc (0:ℝ) τ := ⟨hx.1, hx.2.le⟩
    have hy' : y ∈ Icc (0:ℝ) τ := ⟨hy.1, hy.2.le⟩
    rw [P.inj x hx' y hy']
    constructor
    · intro e
      have h1 : ∀ v ∈ points (d.C.window d.z), v ∈ rm d.c d.u (tm d.c d.z (g' x)) ↔ v ∈ rm d.c d.u (tm d.c d.z (g' y)) := fun v hv => by
        obtain ⟨p, hp, ep⟩ := hC.2.2.1.surjOn (⟨v, hv, rfl⟩ : pt v ∈ vis d.C d.z)
        rw [← svC hx p hp v ep, ← svC hy p hp v ep, e]
      exact Subset.antisymm (fun v hv => (h1 v (hrC hx' hv)).1 hv) fun v hv => (h1 v (hrC hy' hv)).2 hv
    · intro e
      ext p
      have h1 := hsvh (isClosed_past A x) hpq (P.not_mem hx.2)
      have h2 := hsvh (isClosed_past A y) hpq (P.not_mem hy.2)
      constructor
      · intro hp
        obtain ⟨v, hv⟩ := hpC p (h1 hp)
        rw [svC hy p (h1 hp) v hv, ← e, ← svC hx p (h1 hp) v hv]; exact hp
      · intro hp
        obtain ⟨v, hv⟩ := hpC p (h2 hp)
        rw [svC hx p (h2 hp) v hv, e, ← svC hy p (h2 hp) v hv]; exact hp
  -- before the first visit of the disk
  set t₀ := tm d.c d.z (g' 0) with ht₀
  have h0u : t₀ < Tu := htmu ⟨le_rfl, P.pos⟩
  have hT0 : T ≤ t₀ := htmT h0τ
  have hoff : ∀ r, T < r → r ≤ t₀ → d.c.η r ∉ rm d.c d.u T := by
    intro r r1 r2 r3
    rw [← hwin] at r3
    have h1 : fw d.c d.z (usr (r - T)) ∈ vis d.C d.z := by rw [N36_2Fin.fw_usr r1.le]; exact ⟨_, r3, rfl⟩
    obtain ⟨v, hv⟩ := N.ran ⟨_, (usr_mem (sub_nonneg.2 r1.le)).1⟩ h1
    have hv' : g' v = usr (r - T) := by rw [e2 v.2]; exact congrArg Subtype.val hv
    have h2 : r = tm d.c d.z (g' v) := by rw [htm, hv', clk_usr (sub_nonneg.2 r1.le)]; ring
    have h3 : v = 0 := by
      by_contra hne
      have h4 : (0:I) < v := pos_iff_ne_zero.2 hne
      have h5 : g' 0 < g' v := by rw [e2 v.2, e2 ⟨le_rfl, zero_le_one⟩]; exact N.mono h4
      have h6 : g' v < 1 := by rw [hv']; exact (usr_mem (sub_nonneg.2 r1.le)).2
      have := clk_lt (hgI 0).1 h5 h6
      rw [h2, ht₀, htm, htm] at r2; linarith
    have h4 : d.inC (A.run 0) ∈ vis d.C d.z := by
      rw [hrun ⟨le_rfl, zero_le_one⟩, show g' 0 = g' v by rw [h3]; rfl, hv']; exact h1
    have h5 := N.bd _ (N.trace ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) h4
    rw [show A.run 0 = pt 0 from N.start] at h5
    obtain ⟨w, hw, e⟩ := h5
    have : w = 0 := OnePoint.coe_injective e
    rw [this] at hw; exact lt_irrefl (0:ℝ) (show (0:ℝ) < (0:ℂ).im from hw)
  have hflat : ∀ {t}, T ≤ t → t ≤ t₀ → rm d.c d.u t = rm d.c d.u T := fun {t} h h' =>
    still h (hun (h'.trans_lt h0u)) fun r r1 r2 => hoff r r1 (r2.trans h')
  -- the time in the disk
  set w : ℝ → ℝ := fun t => max (g' 0) (usr (t - T)) with hw
  have hwm : ∀ {t}, t ∈ Ico T Tu → w t ∈ Ico (g' 0) (g' τ) := fun {t} ht => by
    refine ⟨le_max_left _ _, max_lt (hgs h0τ hττ P.pos) ?_⟩
    have h1 := usr_lt (sub_nonneg.2 ht.1) (sub_lt_sub_right ht.2 T)
    have h2 : usr (Tu - T) = g' τ := by rw [← hgτ.2, htm, add_sub_cancel_left]; exact usr_clk hgτ.1
    rwa [h2] at h1
  have hκm : ∀ {t}, t ∈ Ico T Tu → κ (w t) ∈ Ico (0:ℝ) τ := fun {t} ht => by
    have h1 := hwm ht
    refine ⟨(Mκ.maps _ ⟨h1.1, h1.2.le⟩).1, ?_⟩
    have := hκs ⟨h1.1, h1.2.le⟩ ⟨h1.1.trans h1.2.le, le_rfl⟩ h1.2
    rwa [hκ τ hττ] at this
  have hrm : ∀ {t}, t ∈ Ico T Tu → rm d.c d.u (tm d.c d.z (g' (κ (w t)))) = rm d.c d.u t := fun {t} ht => by
    have h1 := hwm ht
    rw [hgκ ⟨h1.1, h1.2.le⟩]
    rcases le_total (g' 0) (usr (t - T)) with h | h
    · rw [show w t = usr (t - T) from max_eq_right h]
      congr 1
      show T + clk (usr (t - T)) = t
      rw [clk_usr (sub_nonneg.2 ht.1)]; ring
    · rw [show w t = g' 0 from max_eq_left h, hflat ht.1, hflat hT0 le_rfl]
      have := clk_le (usr_mem (sub_nonneg.2 ht.1)).1.1 h (hg1 h0τ)
      rw [clk_usr (sub_nonneg.2 ht.1)] at this
      rw [ht₀, htm]; linarith
  have hQm : ∀ {t}, t ∈ Ico T Tu → Q (κ (w t)) ∈ Ico (0:ℝ) 1 := fun ht =>
    ⟨(hQI ⟨(hκm ht).1, (hκm ht).2.le⟩).1, hQlt (hκm ht)⟩
  have hwmono : MonotoneOn w (Ico T Tu) := fun x hx y hy hxy => max_le_max le_rfl (by
    rcases hxy.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (usr_lt (sub_nonneg.2 hx.1) (sub_lt_sub_right h T)).le)
  have hκmono : MonotoneOn (fun t => κ (w t)) (Ico T Tu) := fun x hx y hy hxy =>
    Mκ.mono ⟨(hwm hx).1, (hwm hx).2.le⟩ ⟨(hwm hy).1, (hwm hy).2.le⟩ (hwmono hx hy hxy)
  have hat : ∀ {v}, v ∈ Ico (0:ℝ) τ → κ (w (tm d.c d.z (g' v))) = v := fun {v} hv => by
    have hv' : v ∈ Icc (0:ℝ) τ := ⟨hv.1, hv.2.le⟩
    have h1 : w (tm d.c d.z (g' v)) = g' v := by
      show max _ (usr (tm d.c d.z (g' v) - T)) = _
      rw [htm, add_sub_cancel_left, usr_clk (hg1 hv')]
      exact max_eq_right (hgs.monotoneOn h0τ hv' hv.1)
    rw [h1, hκ v hv']
  have hwT : κ (w T) = 0 := by
    have : w T = g' 0 := by
      show max _ (usr (T - T)) = _
      rw [sub_self, show usr 0 = 0 by unfold usr; rw [zero_div]]; exact max_eq_left (hgI 0).1
    rw [this, hκ 0 h0τ]
  refine ⟨fun t => s₀ + clk (Q (κ (w t))), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine continuousOn_const.add (clk_cont.comp (P.contQ.comp (Mκ.cont.comp ?_ fun t ht => ⟨(hwm ht).1, (hwm ht).2.le⟩)
      fun t ht => ⟨(hκm ht).1, (hκm ht).2.le⟩) fun t ht => (hQm ht).2)
    exact continuousOn_const.sup fun t ht => ((usr_cont (sub_nonneg.2 ht.1)).comp (f := fun t => t - T)
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  · intro x hx y hy hxy
    exact add_le_add_right (clk_le (hQm hx).1 (P.mono ⟨(hκm hx).1, (hκm hx).2.le⟩ ⟨(hκm hy).1, (hκm hy).2.le⟩ (hκmono hx hy hxy)) (hQm hy).2) s₀
  · intro s hs
    have h1 := usr_mem (sub_nonneg.2 (show s₀ ≤ s from hs))
    obtain ⟨v, hv, e⟩ := hsur _ h1.1
    have hv' : v ∈ Ico (0:ℝ) τ := ⟨hv.1, lt_of_le_of_ne hv.2 fun h => by rw [h, hQ1] at e; exact h1.2.ne e.symm⟩
    refine ⟨tm d.c d.z (g' v), ⟨htmT hv, htmu hv'⟩, ?_⟩
    show s₀ + clk (Q (κ (w _))) = s
    rw [hat hv', e, clk_usr (sub_nonneg.2 hs)]; ring
  · intro t ht s hs
    show s₀ + _ = s₀ + _ ↔ _
    rw [add_right_inj, clk_inj (hQm ht) (hQm hs), rmQ (hκm ht) (hκm hs), hrm ht, hrm hs]
  · show s₀ + clk (Q (κ (w T))) = s₀
    rw [hwT, hQ0]; unfold clk; simp
  · intro t h1 h2 h3
    have ht : t ∈ Ico T Tu := ⟨h1.le, h2⟩
    have h4 : g' 0 ≤ usr (t - T) := by
      by_contra hn
      have h5 := clk_lt (usr_mem (sub_nonneg.2 ht.1)).1.1 (not_le.1 hn) (hg1 h0τ)
      rw [clk_usr (sub_nonneg.2 ht.1)] at h5
      refine h3 ⟨T, t₀, le_rfl, h1, by rw [ht₀, htm]; linarith, h0u, ?_⟩
      show s₀ + clk (Q (κ (w T))) = s₀ + clk (Q (κ (w t₀)))
      rw [hwT, ht₀, hat ⟨le_rfl, P.pos⟩]
    set v := κ (w t) with hv
    have hvm := hκm ht
    have hvm' : v ∈ Icc (0:ℝ) τ := ⟨hvm.1, hvm.2.le⟩
    have h5 : g' v = usr (t - T) := by
      rw [hv, hgκ ⟨(hwm ht).1, (hwm ht).2.le⟩]; exact max_eq_right h4
    have h6 : tm d.c d.z (g' v) = t := by rw [htm, h5, clk_usr (sub_nonneg.2 ht.1)]; ring
    have h7 : A.run v = β.run (Q v) := by
      refine P.run v hvm' fun s hs y hy hsv hvy e => ?_
      have hs' : s ∈ Ico (0:ℝ) τ := ⟨hs.1, hsv.trans hvm.2⟩
      rcases hy.2.eq_or_lt with h | h
      · rw [h, hQ1] at e; exact (hQlt hs').ne e
      · have hy' : y ∈ Ico (0:ℝ) τ := ⟨hy.1, h⟩
        refine h3 ⟨tm d.c d.z (g' s), tm d.c d.z (g' y), htmT hs, by rw [← h6]; exact htmlt hs hvm' hsv, by rw [← h6]; exact htmlt hvm' hy hvy, htmu hy', ?_⟩
        show s₀ + clk (Q (κ (w _))) = s₀ + clk (Q (κ (w _)))
        rw [hat hs', hat hy', e]
    refine ⟨clk (Q v), clk_nonneg (hQm ht).1 (hQm ht).2, rfl, ?_⟩
    rw [usr_clk (hQm ht).2, ← h7, hrun (hvI hvm'), N36_2Fin.fw_lt (hg1 hvm')]
    exact congrArg (fun x => pt (d.c.η x)) h6

end IGBlueprint.Lib.N50_2Fin.LastZ
