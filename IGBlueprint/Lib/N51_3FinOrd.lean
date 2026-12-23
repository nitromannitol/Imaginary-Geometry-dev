import IGBlueprint.Lib.N51_3FinFre
import IGBlueprint.Lib.N51_3FinPrs

/-!
# Node 51.3: a component is filled without interruption, outside the cells

`order_out`: let `V` be a component of the half-plane off the curve at the time `s`, and let the seeds `z i`, `z j` be in `V`. If the cell of the
seed `z k` is visited between the cells of `z i` and `z j`, and all three after the time `s`, then `z k` is in `V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part part_part)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past prefix_antisymm strict_part)

local notation "I" => unitInterval

/-- Two components which meet are equal. -/
theorem sv_eq {P : Set Sph} (hP : IsClosed P) {x y p : Sph} (hx : x ∈ half) (hxP : x ∉ P) (hy : y ∈ half) (hyP : y ∉ P) (h1 : p ∈ Sv P x)
    (h2 : p ∈ Sv P y) : Sv P x = Sv P y := by
  rw [sv_half hP hx hxP] at h1 ⊢
  rw [sv_half hP hy hyP] at h2 ⊢
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

theorem sv_open {P : Set Sph} (hP : IsClosed P) {x : Sph} (hx : x ∈ half) (hxP : x ∉ P) : IsOpen (Sv P x) := by
  rw [sv_half hP hx hxP]; exact (N36_2Fin.isOpen_half.sdiff hP).connectedComponentIn

theorem sv_sub {P : Set Sph} (hP : IsClosed P) {x : Sph} (hx : x ∈ half) (hxP : x ∉ P) : Sv P x ⊆ half \ P := by
  rw [sv_half hP hx hxP]; exact connectedComponentIn_subset _ _

theorem sv_self {P : Set Sph} (hP : IsClosed P) {x : Sph} (hx : x ∈ half) (hxP : x ∉ P) : x ∈ Sv P x := by
  rw [sv_half hP hx hxP]; exact mem_connectedComponentIn ⟨hx, hxP⟩

section
variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ} {c : Curve} {a : ℝ} {z : ℂ}

/-- An interior visit of the branch before its cut. -/
theorem Sit.evt (h : Sit S B e Z v c a z) {u : ℝ} (hu : u ∈ Ico 0 a) (hh : c.run u ∈ half) : c.part 0 u ∈ Bf S B (c.part 0 a) := by
  have h1 : u / a ∈ Ico (0:ℝ) 1 := ⟨div_nonneg hu.1 h.pos.le, (div_lt_one h.pos).2 hu.2⟩
  have h2 : (c.part 0 a).part 0 (u / a) = c.part 0 u := by
    rw [part_part c h.mem ⟨h1.1, h1.2.le⟩, mul_div_cancel₀ _ h.pos.ne']
  have h3 := h.grown.2 _ h1
  rw [h2] at h3
  exact ⟨⟨by rw [part_fin c (h.inI ⟨hu.1, hu.2.le⟩)]; exact hh, h3⟩, h2 ▸ strict_part h.grown.1 h1⟩

/-- The events before the cut are beginnings of the branch. -/
theorem Sit.piece (h : Sit S B e Z v c a z) {A : Curve} (hA : A ∈ Bf S B (c.part 0 a)) : ∃ u ∈ Ico 0 a, A = c.part 0 u := by
  obtain ⟨u, hu, rfl⟩ := strict_piece hA.2
  exact ⟨a * u, ⟨mul_nonneg h.pos.le hu.1, mul_lt_of_lt_one_right h.pos hu.2⟩, part_part c h.mem ⟨hu.1, hu.2.le⟩⟩

end

/-- The insertion with the branches to the seeds. -/
structure Brs (Z : Curve) (t : ℕ → ℝ) (C : ℕ → Region) (b : ℕ → Curve) (X : Curve) (T : ℝ → ℝ) (S : Set Sph) (B : Sph → Curve) (e : BoundaryList)
    (v : Curve → ℝ) (c : ℕ → Curve) (a : ℕ → ℝ) (z : ℕ → ℂ) : Prop where
  flt : Flt Z t C b X T
  sit : ∀ i, Sit S B e Z v (c i) (a i) (z i)
  pos : ∀ i, t i = mt S B v (c i) (a i)
  cell : ∀ i, C i = ((c i).part 0 (a i)).atPoint (z i)
  same : ∀ i j, pt (z i) ∈ C j → t i = t j
  rad : ∀ i, ∃ r, Whole r ∧ c i = r.path.map (diskToHalf (z i))

namespace Brs

variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}
  {c : ℕ → Curve} {a : ℕ → ℝ} {z : ℕ → ℂ} (h : Brs Z t C b X T S B e v c a z)
include h

theorem zh (i : ℕ) : pt (z i) ∈ half := ⟨_, (h.sit i).cut.hq, rfl⟩

theorem bef (i : ℕ) {s : ℝ} (hs : s ∈ I) (hlt : T s < t i) :
    pt (z i) ∉ Past X s ∧ Sv (Past X s) (pt (z i)) = Sv (Past (c i) (bt S B v (c i) (a i) (T s))) (pt (z i)) ∧
      bt S B v (c i) (a i) (T s) ∈ Ico 0 (a i) := by
  obtain ⟨h1, h2⟩ := h.flt.before h.sit h.pos h.cell h.same hs hlt
  exact ⟨h1, h2, ((h.sit i).bt_mem _).1, (h.sit i).bt_lt (h.flt.maps hs).1 (by rw [← h.pos i]; exact hlt)⟩

theorem order_out {s : ℝ} (hs : s ∈ I) {i j k : ℕ} (hij : pt (z j) ∈ Sv (Past X s) (pt (z i))) (h1 : T s < t i) (h2 : t i < t k) (h3 : t k < t j) :
    pt (z k) ∈ Sv (Past X s) (pt (z i)) := by
  have hP := isClosed_past X s
  obtain ⟨ni, ei, si⟩ := h.bef i hs h1
  obtain ⟨nk, ek, sk⟩ := h.bef k hs (h1.trans h2)
  obtain ⟨nj, ej, sj⟩ := h.bef j hs ((h1.trans h2).trans h3)
  set V := Sv (Past X s) (pt (z i)) with hV
  have eV : V = Sv (Past X s) (pt (z j)) := sv_eq hP (h.zh i) ni (h.zh j) nj hij (sv_self hP (h.zh j) nj)
  have hVo : IsOpen V := sv_open hP (h.zh i) ni
  have hVh : V ⊆ half := fun x hx => (sv_sub hP (h.zh i) ni hx).1
  set σi := bt S B v (c i) (a i) (T s) with hσi
  set σj := bt S B v (c j) (a j) (T s) with hσj
  set σk := bt S B v (c k) (a k) (T s) with hσk
  have hai := (h.sit i).mem.2
  have haj := (h.sit j).mem.2
  have hak := (h.sit k).mem.2
  -- an event of the branch to `z j` in `V`
  obtain ⟨rj, hrj, hrj'⟩ := h.rad j
  obtain ⟨u, hu, huV⟩ := grow_ex hrj (h.sit j).cut.hq hrj' sj.1 (show σj < (σj + a j) / 2 by linarith [sj.2]) (by linarith [sj.2])
  rw [← ej, ← eV] at huV
  have huj : u ∈ Ico 0 (a j) := ⟨sj.1.trans hu.1.le, hu.2.trans_lt (by linarith [sj.2])⟩
  have hF' := (h.sit j).evt huj (hVh huV)
  have hfin : ((c j).part 0 u).finish ∈ ((c i).part 0 σi).atPoint (z i) := by
    rw [part_fin _ ((h.sit j).inI ⟨huj.1, huj.2.le⟩)]
    have h4 := huV
    rw [ei, sv_half (isClosed_past _ _) (h.zh i) (by rw [← trace_past _ ((h.sit i).inI ⟨si.1, si.2.le⟩)]; exact (h.sit i).off ⟨si.1, si.2.le⟩)] at h4
    show _ ∈ connectedComponentIn (half \ ((c i).part 0 σi).trace) _
    rw [trace_past _ ((h.sit i).inI ⟨si.1, si.2.le⟩)]; exact h4
  obtain ⟨τ, hτ, hpF⟩ := (h.sit i).event si hF'.1 hfin
  -- a common event `D` in `V`
  obtain ⟨ri, hri, hri'⟩ := h.rad i
  obtain ⟨d, hd, hdV⟩ := grow_ex hri (h.sit i).cut.hq hri' si.1 (show σi < (σi + τ) / 2 by linarith [hτ.1]) (by linarith [hτ.1, hτ.2])
  rw [← ei] at hdV
  have hdτ : d < τ := hd.2.trans_lt (by linarith [hτ.1])
  have hdi : d ∈ Ico 0 (a i) := ⟨si.1.trans hd.1.le, hdτ.trans_le hτ.2⟩
  have hdI := (h.sit i).inI ⟨hdi.1, hdi.2.le⟩
  have hD := (h.sit i).evt hdi (hVh hdV)
  have hDj : ((c i).part 0 d).Prefix (c j) :=
    prefix_trans (prefix_trans (prefix_part hdI ((h.sit i).inI ⟨si.1.trans hτ.1.le, hτ.2⟩) hdτ.le) hpF) (prefix_self_part ((h.sit j).inI ⟨huj.1, huj.2.le⟩))
  have hvD : v ((c i).part 0 d) < t i := by rw [h.pos i]; exact (h.sit i).rd.lt_ps (h.sit i).grown hD
  -- the events `E`, `F` of the other two branches
  have hR := (h.sit i).rd
  obtain ⟨_, ⟨E, hE, rfl⟩, hE'⟩ := exists_lt_of_lt_csSup ((h.sit k).grown.ne hR.tree) (show t i < sSup (v '' Bf S B ((c k).part 0 (a k))) from h2.trans_eq (h.pos k))
  obtain ⟨_, ⟨F, hF, rfl⟩, hF''⟩ := exists_lt_of_lt_csSup ((h.sit j).grown.ne hR.tree) (show t k < sSup (v '' Bf S B ((c j).part 0 (a j))) from h3.trans_eq (h.pos j))
  have hEk : v E < t k := by rw [h.pos k]; exact hR.lt_ps (h.sit k).grown hE
  have hDF : ((c i).part 0 d).Prefix F := by
    obtain ⟨x, hx, ex⟩ := hDj
    obtain ⟨y, hy, ey⟩ := (h.sit j).piece hF
    have hyI := (h.sit j).inI ⟨hy.1, hy.2.le⟩
    rcases le_total x y with h4 | h4
    · rw [← ex, ey]; exact prefix_part hx hyI h4
    · exfalso
      have h5 : F.Prefix ((c i).part 0 d) := by rw [← ex, ey]; exact prefix_part hyI hx h4
      by_cases h6 : F = (c i).part 0 d
      · rw [h6] at hF''; linarith
      · linarith [hR.mono hF.1 hD.1 ⟨h5, h6⟩]
  have hDE : ((c i).part 0 d).Prefix E := by
    by_contra hn
    linarith [(hR.conv hD.1 hF.1 hE.1 hDF hn).1 (hvD.trans hE')]
  -- so `D` is a beginning of the branch to `z k`
  obtain ⟨y, hy, ey⟩ := (h.sit k).piece hE
  have hyI := (h.sit k).inI ⟨hy.1, hy.2.le⟩
  obtain ⟨x, hx, ex⟩ := hDE
  have hxy : y * x ∈ Icc 0 (a k) := ⟨mul_nonneg hy.1 hx.1, (mul_le_of_le_one_right hy.1 hx.2).trans hy.2.le⟩
  have hxI := (h.sit k).inI hxy
  have eD : (c k).part 0 (y * x) = (c i).part 0 d := by rw [← ex, ey, part_part _ hyI hx]
  have hσx : σk ≤ y * x := by
    by_contra! h4
    have h5 : mt S B v (c k) (y * x) ≤ T s :=
      ((h.sit k).mt_strict.monotoneOn hxy ⟨sk.1, sk.2.le⟩ h4.le).trans ((h.sit k).mt_bt (h.flt.maps hs).1)
    have h6 := Sit.lt_mt (S := S) (B := B) (v := v) (c := c i) (a := a i) (C := T s) ⟨hdi.1, hdi.2.le⟩ hd.1
    unfold mt at h5 h6
    rw [eD] at h5; linarith
  obtain ⟨rk, hrk, hrk'⟩ := h.rad k
  have hcl := grow_cl hrk (h.sit k).cut.hq hrk' sk.1 hσx (by linarith [hy.2, mul_le_of_le_one_right hy.1 hx.2])
  have hrun : (c k).run (y * x) = (c i).run d := by rw [← part_fin _ hxI, eD, part_fin _ hdI]
  rw [hrun, ← ek] at hcl
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hcl V hVo hdV
  rw [hV, sv_eq hP (h.zh i) ni (h.zh k) nk hp hp']
  exact sv_self hP (h.zh k) nk

end Brs

end IGBlueprint.Lib.N51_3Fin
