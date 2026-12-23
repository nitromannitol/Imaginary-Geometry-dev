import IGBlueprint.Lib.N49_5FinSec

/-!
# Node 49.5: each disk of the limit band is a disk of the late bands

`link`: `mv u (v n)` carries a disk of `Z` with its arcs, its chord and its lifted secants to a disk of the late band `B n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- A map and its inverse on a curve. -/
theorem map_back {c : Curve} {Φ Ψ : SphereMap} (h1 : ContinuousOn Φ c.trace) (h2 : ∀ x ∈ c.trace, Ψ (Φ x) = x) (h3 : ContinuousOn Ψ (Φ '' c.trace)) :
    (c.map Φ).map Ψ = c := by
  have hr := (N17_2Window.continuous_run c).continuousOn (s := Icc (0 : ℝ) 1)
  have hc : ContinuousOn (fun t => Φ (c.run t)) (Icc 0 1) := h1.comp hr fun t ht => ⟨t, ht, rfl⟩
  have e1 : c.map Φ = Curve.ofFun fun t => Φ (c.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c]
    exact N62_7Fin.map_ofFun hr hc
  rw [e1, N62_7Fin.map_ofFun hc (h3.comp hc fun t ht => ⟨_, ⟨t, ht, rfl⟩, rfl⟩)]
  exact (N62_7Fin.ofFun_congr (g := c.run) hr fun t ht => (h2 _ ⟨t, ht, rfl⟩).symm).trans (N62_7Fin.ofFun_run c)

/-- A piece of a curve, carried there and back. -/
theorem between_back {c d : Curve} {Φ Ψ : SphereMap} {K : Set Sph} (hK : c.trace ⊆ K) (h1 : ContinuousOn Φ K) (hi : InjOn Φ K)
    (h2 : ∀ x ∈ K, Ψ (Φ x) = x) (h3 : ContinuousOn Ψ (Φ '' K)) (hd : c.map Φ = d) {a b : Sph} (hp : c.precedes a b) :
    (d.between (Φ a) (Φ b)).map Ψ = c.between a b := by
  obtain ⟨σ, hσ⟩ := exists_seen (h1.mono hK) (hi.mono hK)
  rw [hd] at hσ
  have hs := (N15_8Fin.between_sub hp).trans hK
  rw [hσ.between hp]
  exact map_back (h1.mono hs) (fun x hx => h2 x (hs hx)) (h3.mono (image_mono hs))

namespace Seq

variable {u : ℂ} {v : ℕ → ℂ} {Z : BankPair} {X : Curve} {B : ℕ → BankPair} {X' : ℕ → Curve} (h : Seq u v Z X B X')
include h

/-- **The disks of the limit band are seen by the late bands.** -/
theorem link (hF : Fof Z X) {C : Chamber} (hC : C ∈ Z.disks) : ∀ᶠ n in atTop, Link u (v n) Z X (B n) (X' n) C := by
  have T := hF.toCof.two
  have hO := pre_of_ordered hF.band
  have ent := hF.toCof.time_pos (s := .left) hC.1.1 (hF.toCof.leave_ne hC)
  obtain ⟨c, hc, c0, c1, hct, -, hcX⟩ := h.front hF ent
  have f := h.fine_c hc c0 c1
  have hfin := (hF.toCof.hd f.good).fin
  have hcl := disk_time hF hC hc (hct _)
  have hCc := (T.disk_out hc hfin).2 ⟨hC, hcl⟩
  obtain ⟨μ, hμ, hμ1, hev⟩ := h.late_c hc c0 c1
  have hl : ∀ s, 0 < (Z s).firstTime {C.leave} := fun s =>
    (h.time_pos (contact_on s hc) c0).trans_le (hcl s).2.2
  choose a ha b hb hbl hsec using fun s => h.secs s (hl s)
  filter_upwards [hev, hsec .left, hsec .right] with n L s1 s2
  have hv := h.hv n
  have hsec' : ∀ s, _ := fun s => show ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r (b s) 1 ∧ r 1 = 1 ∧ ∀ a', startingSecants (B n s) a' → ∀ t ∈ Ico (b s) 1,
      ∀ q ∈ Ioo t 1, a' (r t) (r q) = a s t q + ddArg (mv u (v n)) ((Z s).run t) ((Z s).run q) by cases s; exacts [s1, s2]
  set c' := mv u (v n) c with hc'
  have hbd := h.bd n
  have hOB := pre_of_ordered hbd.ord
  have T' := two_of hOB
  have hf' := hbd.hf L.ne
  have hc'0 : c' ≠ pt 0 := mv_ne c0
  obtain ⟨C', hC', e⟩ := L.disk hCc
  have hCB := (T'.disk_out L.mem hf').1 hC'
  have n1 := L.n2.mono hv (show μ / 8 ≤ μ by linarith) hμ1
  have n2 := L.n1.mono h.hu (show μ / 8 ≤ μ / 2 by linarith) (by linarith)
  -- the inverse
  have hinv : ∀ x ∈ Reg μ, mv u (v n) (mv (v n) u x) = x := fun x hx => mv_inv hv h.hu n1 hx
  have hΨ : ContinuousOn (mv u (v n)) (mv (v n) u '' Reg μ) :=
    (mv_cont h.hu n2).mono (by rintro _ ⟨x, hx, rfl⟩; exact mv_reg hv h.hu n1 hx)
  have hKB : ∀ s, (Zo (B n) c' s).trace ⊆ Reg μ := fun s => (walk_closed s).trans L.car.reg
  have hcon := (disk_closed hC').trans L.car.reg
  have hle := N57_2Fin.enter_front hC'
  have mE : C'.enter ∈ Reg μ := hcon (frontier_subset_closure hle.1)
  have mL : C'.leave ∈ Reg μ := hcon (frontier_subset_closure hle.2)
  have hdisk : C.image (mv u (v n)) = C' := by
    rw [← e]
    have e1 : ((C'.image (mv (v n) u)).image (mv u (v n))).U = C'.U := by
      show mv u (v n) '' (mv (v n) u '' C'.U) = C'.U
      rw [image_image]
      exact (image_congr fun x hx => hinv x (hcon (subset_closure hx))).trans (image_id' _)
    have e2 : ((C'.image (mv (v n) u)).image (mv u (v n))).enter = C'.enter := hinv _ mE
    have e3 : ((C'.image (mv (v n) u)).image (mv u (v n))).leave = C'.leave := hinv _ mL
    cases hx : (C'.image (mv (v n) u)).image (mv u (v n))
    cases hy : C'
    rw [hx, hy] at e1 e2 e3
    simp only at e1 e2 e3
    rw [e1, e2, e3]
  have hen : C.enter = mv (v n) u C'.enter := by rw [← e]; rfl
  have hlv : C.leave = mv (v n) u C'.leave := by rw [← e]; rfl
  have hΦ := mv_cont hv n1
  have hΦi := mv_inj hv h.hu n1
  refine ⟨⟨μ / 2, n2, ?_⟩, by rw [hdisk]; exact hCB.1, fun s => ?_, ?_, fun s a' ha' => ⟨a s, ha s, ?_⟩⟩
  · refine (disk_closed hCc).trans ?_
    have h3 := L.car.closed
    rw [L.back] at h3
    rw [h3]; rintro _ ⟨x, hx, rfl⟩; exact mv_reg hv h.hu n1 (L.car.reg hx)
  · rw [hdisk, ← T.out_across hc hfin hC hcl s, ← T'.out_across L.mem hf' hCB.1 hCB.2 s]
    have hb' := L.car.bank s
    rw [L.back] at hb'
    show ((Zo Z c s).between C.leave C.enter).map _ = (Zo (B n) c' s).between C'.leave C'.enter
    rw [hen, hlv]
    exact between_back (hKB s) hΦ hΦi hinv hΨ hb' (hC'.2.2.1 s)
  · rw [hdisk]
    have hp := L.car.path
    rw [L.back] at hp
    have HD := hd_of hOB L.mem (by rw [hbd.start]; exact L.ne)
    have HD' := hd_of hO hc (by rw [h.up.start]; exact c1)
    obtain ⟨m1, m2⟩ := HD.ends hCB.2 hCB.1
    obtain ⟨m3, m4⟩ := HD'.ends hcl hC
    have p1 : (X' n).precedes C'.enter C'.leave := by
      obtain ⟨-, g1, g2, g3, -⟩ := hOB.tiled.1 C' hCB.1; exact ⟨g1, g2, g3.le⟩
    have p2 : X.precedes C.enter C.leave := by
      obtain ⟨-, g1, g2, g3, -⟩ := hO.tiled.1 C hC; exact ⟨g1, g2, g3.le⟩
    have q1 : C'.piece (Xo (X' n) c') = C'.piece (X' n) := head_between HD.time m1 m2 p1
    have q2 : C.piece (Xo X c) = C.piece X := head_between HD'.time m3 m4 p2
    rw [← q1, ← q2]
    show ((Xo X c).between C.enter C.leave).map _ = (Xo (X' n) c').between C'.enter C'.leave
    rw [hen, hlv]
    exact between_back ((trace_closed L.car.pre).trans L.car.reg) hΦ hΦi hinv hΨ hp ((head_prec HD.time m1 m2).2 p1)
  · obtain ⟨r, r1, r2, r3⟩ := hsec' s
    obtain ⟨t₁, ht₁, t₂, ht₂, hlt, g1, g2, g3⟩ := edge_times (h.simple s) hC
    have hbt : b s < t₁ := by
      have := hbl s
      rwa [← g1, show (Z s).firstTime {(Z s).run t₁} = t₁ from N15_1.firstTime_run (h.simple s) ht₁] at this
    have hin : ∀ t ∈ Ico (0 : ℝ) 1, (Z s).run t ∈ (Z.across C s).openTrace → t ∈ Ico (b s) 1 := fun t ht hm => by
      rw [g3] at hm
      obtain ⟨t', ht', e'⟩ := hm
      have := h.simple s ⟨ht₁.1.trans ht'.1.le, ht'.2.le.trans ht₂.2⟩ ⟨ht.1, ht.2.le⟩ e'
      rw [← this]; exact ⟨hbt.le.trans ht'.1.le, ht'.2.trans_le ht₂.2⟩
    intro t ht q hq hm hm'
    have k1 := hin t ht hm
    have k2 := hin q ⟨ht.1.trans hq.1.le, hq.2⟩ hm'
    have j1 : t ∈ Icc (b s) 1 := ⟨k1.1, k1.2.le⟩
    have j2 : q ∈ Icc (b s) 1 := ⟨k2.1, k2.2.le⟩
    have j3 : (1 : ℝ) ∈ Icc (b s) 1 := ⟨(hb s).2.le, le_rfl⟩
    have lt1 : r q < 1 := by have := r1.mono j2 j3 k2.2; rwa [r2] at this
    exact ⟨r t, ⟨(r1.maps t j1).1, (r1.mono j1 j2 hq.1).trans lt1⟩, r q, ⟨r1.mono j1 j2 hq.1, lt1⟩, r1.run t j1, r1.run q j2, r3 a' ha' t k1 q hq⟩

end Seq

end IGBlueprint.Lib.N49_5Fin
