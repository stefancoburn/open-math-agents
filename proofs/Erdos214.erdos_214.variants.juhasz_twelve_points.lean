import FormalConjectures.ErdosProblems.«214»

/-!
Juhász's 12-point construction (`¬ HasRedCopies 12`): open 1/2-disks at the lattice
`(2a + b, 7b/4)` are unit-distance-avoiding and cover the plane within radius `√(27/20)`.
A 4×3 grid `K` of 12 points covers the disk of radius `√(27/20)` by open 1/2-disks;
using the orthonormal frame determined by three grid points of any congruent copy `p`,
the nearest lattice point to the frame origin lies within distance 1/2 of some `p i`.
-/

open scoped EuclideanGeometry Congruent

private lemma parseval2 {a b c d dx dy : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1)
    (h0 : a * c + b * d = 0) : (dx * a + dy * b) ^ 2 + (dx * c + dy * d) ^ 2 = dx ^ 2 + dy ^ 2 := by
  have hdet : (a * d - b * c) ^ 2 = 1 := by nlinarith only [hab, hcd, h0]
  rcases sq_eq_one_iff.mp hdet with h | h
  · have hc : c = -b := by linear_combination a * h0 - b * h - c * hab
    have hd' : d = a := by linear_combination b * h0 + a * h - d * hab
    rw [hc, hd']; linear_combination (dx ^ 2 + dy ^ 2) * hab
  · have hc : c = b := by linear_combination a * h0 - b * h - c * hab
    have hd' : d = -a := by linear_combination b * h0 + a * h - d * hab
    rw [hc, hd']; linear_combination (dx ^ 2 + dy ^ 2) * hab

private lemma lat_cover (qx qy : ℝ) :
    ∃ a b : ℤ, (qx - (2 * (a : ℝ) + b)) ^ 2 + (qy - 7 / 4 * (b : ℝ)) ^ 2 ≤ 27 / 20 := by
  have hcore (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      s ^ 2 + 49 / 16 * t ^ 2 ≤ 27 / 20 ∨ (1 - s) ^ 2 + 49 / 16 * (1 - t) ^ 2 ≤ 27 / 20 := by
    have h1 {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (h : 2 * s + 49 / 8 * t ≤ 65 / 16) :
        s ^ 2 + 49 / 16 * t ^ 2 ≤ 27 / 20 := by
      nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1), mul_nonneg ht0 (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h), mul_nonneg hs0 ht0,
        mul_nonneg (sub_nonneg.mpr hs1) ht0]
    rcases le_total (2 * s + 49 / 8 * t) (65 / 16) with h | h
    · exact .inl (h1 hs0 hs1 ht0 h)
    · exact .inr (h1 (by linarith only [hs1]) (by linarith only [hs0]) (by linarith only [ht1]) (by linarith only [h]))
  set b0 : ℤ := ⌊4 * qy / 7⌋; set a0 : ℤ := ⌊(qx - b0) / 2⌋
  have hv0 : (b0 : ℝ) ≤ 4 * qy / 7 := Int.floor_le _
  have hv1 : 4 * qy / 7 < b0 + 1 := Int.lt_floor_add_one _
  have hh0 : (a0 : ℝ) ≤ (qx - b0) / 2 := Int.floor_le _
  have hh1 : (qx - b0) / 2 < a0 + 1 := Int.lt_floor_add_one _
  set t : ℝ := 4 * qy / 7 - b0; set s : ℝ := qx - b0 - 2 * a0
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hv0]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hv1]
  have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hh0]
  have hs2 : s ≤ 2 := by dsimp [s]; linarith only [hh1]
  have ey0 : qy - 7 / 4 * (b0 : ℝ) = 7 / 4 * t := by dsimp [t]; ring
  have ey1 : qy - 7 / 4 * ((b0 + 1 : ℤ) : ℝ) = -(7 / 4 * (1 - t)) := by dsimp [t]; push_cast; ring
  rcases le_total s 1 with hs | hs
  · rcases hcore s t hs0 hs ht0 ht1 with hc | hc
    · exact ⟨a0, b0, by rw [show qx - (2 * (a0 : ℝ) + b0) = s by dsimp [s]; ring, ey0]; nlinarith only [hc]⟩
    · exact ⟨a0, b0 + 1, by rw [show qx - (2 * (a0 : ℝ) + ((b0 + 1 : ℤ) : ℝ)) = -(1 - s) by dsimp [s]; push_cast; ring, ey1]; nlinarith only [hc]⟩
  · rcases hcore (2 - s) t (by linarith only [hs2]) (by linarith only [hs]) ht0 ht1 with hc | hc
    · exact ⟨a0 + 1, b0, by rw [show qx - (2 * ((a0 + 1 : ℤ) : ℝ) + b0) = -(2 - s) by dsimp [s]; push_cast; ring, ey0]; nlinarith only [hc]⟩
    · exact ⟨a0, b0 + 1, by rw [show qx - (2 * (a0 : ℝ) + ((b0 + 1 : ℤ) : ℝ)) = 1 - (2 - s) by dsimp [s]; push_cast; ring, ey1]; nlinarith only [hc]⟩

theorem OMA.solution : type_of% @Erdos214.erdos_214.variants.juhasz_twelve_points := by
  intro hR
  let L (a b : ℤ) : ℝ² := !₂[2 * (a : ℝ) + b, 7 / 4 * (b : ℝ)]
  let S : Set ℝ² := {x | ∃ a b : ℤ, dist x (L a b) < 1 / 2}
  let X : Fin 4 → ℝ := ![-45 / 50, -15 / 50, 15 / 50, 45 / 50]
  let Y : Fin 3 → ℝ := ![-39 / 50, 0, 39 / 50]
  let K (i : Fin 12) : ℝ² := !₂[X ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩, Y ⟨i.1 / 4, by omega⟩]
  have hdsq (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
  have hS : Erdos214.UnitDistanceAvoiding S := by
    rintro x ⟨a, b, hab⟩ y ⟨a', b', hab'⟩ hxy
    by_cases he : a = a' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := he; linarith [dist_triangle_right x y (L a b)]
    · have hsep : (64 : ℤ) ≤ 16 * (2 * (a - a') + (b - b')) ^ 2 + 49 * (b - b') ^ 2 := by
        have hdb : b - b' = 0 ∨ b - b' = 1 ∨ b - b' = -1 ∨ 2 ≤ b - b' ∨ b - b' ≤ -2 := by omega
        rcases hdb with h | h | h | h | h
        · have : a - a' ≤ -1 ∨ 1 ≤ a - a' := by omega
          rcases this with h2 | h2 <;> nlinarith
        · have : 2 * (a - a') + 1 ≤ -1 ∨ 1 ≤ 2 * (a - a') + 1 := by omega
          rcases this with h2 | h2 <;> nlinarith
        · have : 2 * (a - a') - 1 ≤ -1 ∨ 1 ≤ 2 * (a - a') - 1 := by omega
          rcases this with h2 | h2 <;> nlinarith
        · nlinarith [sq_nonneg (2 * (a - a') + (b - b'))]
        · nlinarith [sq_nonneg (2 * (a - a') + (b - b'))]
      have hsepR : (64 : ℝ) ≤ 16 * (2 * ((a : ℝ) - a') + ((b : ℝ) - b')) ^ 2 + 49 * ((b : ℝ) - b') ^ 2 := by
        exact_mod_cast hsep
      have h4 : (4 : ℝ) ≤ dist (L a b) (L a' b') ^ 2 := by rw [hdsq]; simp [L]; nlinarith
      have h2 : 2 ≤ dist (L a b) (L a' b') := by nlinarith [dist_nonneg (x := L a b) (y := L a' b')]
      rw [dist_comm] at hab
      linarith [dist_triangle (L a b) x (L a' b'), dist_triangle x y (L a' b')]
  have hKinj : Function.Injective K := fun i j h => by
    have h0 : X ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ = X ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ := by
      simpa [K] using congrArg (fun v : ℝ² => v 0) h
    have h1 : Y ⟨i.1 / 4, by omega⟩ = Y ⟨j.1 / 4, by omega⟩ := by
      simpa [K] using congrArg (fun v : ℝ² => v 1) h
    have ha : (⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ := by
      generalize (⟨i.1 % 4, _⟩ : Fin 4) = a at h0 ⊢; generalize (⟨j.1 % 4, _⟩ : Fin 4) = b at h0 ⊢
      fin_cases a <;> fin_cases b <;> simp [X] at h0 ⊢ <;> norm_num at h0
    have hb : (⟨i.1 / 4, by omega⟩ : Fin 3) = ⟨j.1 / 4, by omega⟩ := by
      generalize (⟨i.1 / 4, _⟩ : Fin 3) = a at h1 ⊢; generalize (⟨j.1 / 4, _⟩ : Fin 3) = b at h1 ⊢
      fin_cases a <;> fin_cases b <;> simp [Y] at h1 ⊢ <;> norm_num at h1
    have ha' := congrArg Fin.val ha; have hb' := congrArg Fin.val hb; dsimp at ha' hb'
    exact Fin.ext (by omega)
  obtain ⟨p, hpS, hc⟩ := hR S hS K hKinj
  have hd (i j : Fin 12) : (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 =
      (K i 0 - K j 0) ^ 2 + (K i 1 - K j 1) ^ 2 := by
    rw [← hdsq, ← hdsq, (congruent_iff_dist_eq.mp hc) i j]
  have hK5 : K 5 0 = -15 / 50 ∧ K 5 1 = 0 := by simp [K, X, Y]
  have hK6 : K 6 0 = 15 / 50 ∧ K 6 1 = 0 := by simp [K, X, Y]
  have hK9 : K 9 0 = -15 / 50 ∧ K 9 1 = 39 / 50 := by simp [K, X, Y]
  let ox := (p 5 0 + p 6 0) / 2; let oy := (p 5 1 + p 6 1) / 2
  let ux := (5 / 3 : ℝ) * (p 6 0 - p 5 0); let uy := (5 / 3 : ℝ) * (p 6 1 - p 5 1)
  let vx := (50 / 39 : ℝ) * (p 9 0 - p 5 0); let vy := (50 / 39 : ℝ) * (p 9 1 - p 5 1)
  have hu2 : ux ^ 2 + uy ^ 2 = 1 := by
    have h := hd 6 5; rw [hK5.1, hK5.2, hK6.1, hK6.2] at h; dsimp [ux, uy]; linear_combination (25 / 9 : ℝ) * h
  have hv2 : vx ^ 2 + vy ^ 2 = 1 := by
    have h := hd 9 5; rw [hK5.1, hK5.2, hK9.1, hK9.2] at h; dsimp [vx, vy]; linear_combination (2500 / 1521 : ℝ) * h
  have huv : ux * vx + uy * vy = 0 := by
    have h1 := hd 6 5; have h2 := hd 9 5; have h3 := hd 9 6
    rw [hK5.1, hK5.2, hK6.1, hK6.2] at h1; rw [hK5.1, hK5.2, hK9.1, hK9.2] at h2; rw [hK6.1, hK6.2, hK9.1, hK9.2] at h3
    dsimp [ux, uy, vx, vy]; linear_combination (125 / 117 : ℝ) * (h1 + h2 - h3)
  have hproj (i : Fin 12) : (p i 0 - ox) * ux + (p i 1 - oy) * uy = K i 0 ∧
      (p i 0 - ox) * vx + (p i 1 - oy) * vy = K i 1 := by
    have h5 := hd i 5; have h6 := hd i 6; have h9 := hd i 9
    rw [hK5.1, hK5.2] at h5; rw [hK6.1, hK6.2] at h6; rw [hK9.1, hK9.2] at h9
    constructor
    · dsimp [ox, oy, ux, uy]; linear_combination (5 / 6 : ℝ) * (h5 - h6)
    · have h59 := hd 9 5; rw [hK5.1, hK5.2, hK9.1, hK9.2] at h59
      dsimp [ox, oy, vx, vy]
      linear_combination (25 / 39 : ℝ) * (h5 - h9 + h59) - (3 / 10 : ℝ) * huv
  obtain ⟨a, b, hab⟩ := lat_cover ox oy
  let lx := 2 * (a : ℝ) + b; let ly := 7 / 4 * (b : ℝ)
  let zx := (lx - ox) * ux + (ly - oy) * uy; let zy := (lx - ox) * vx + (ly - oy) * vy
  have hzr : zx ^ 2 + zy ^ 2 ≤ 27 / 20 := by
    have h1 := parseval2 hu2 hv2 huv (dx := lx - ox) (dy := ly - oy)
    change zx ^ 2 + zy ^ 2 = (lx - ox) ^ 2 + (ly - oy) ^ 2 at h1
    rw [h1, show (lx - ox) ^ 2 + (ly - oy) ^ 2 = (ox - lx) ^ 2 + (oy - ly) ^ 2 by ring]
    exact hab
  have hcover (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 27 / 20) :
      ∃ c : Fin 4, ∃ d : Fin 3, (x - X c) ^ 2 ≤ 9 / 100 ∧ (y - Y d) ^ 2 ≤ 1521 / 10000 := by
    have hbx : ∃ c : Fin 4, (x - X c) ^ 2 ≤ 9 / 100 := by
      have hx1 : x ≤ 117 / 100 := by nlinarith only [h, sq_nonneg y, sq_nonneg (x - 117 / 100)]
      have hx2 : -117 / 100 ≤ x := by nlinarith only [h, sq_nonneg y, sq_nonneg (x + 117 / 100)]
      rcases le_total x (-6 / 10) with c1 | c1
      · exact ⟨0, by simp [X]; nlinarith only [hx2, c1]⟩
      rcases le_total x 0 with c2 | c2
      · exact ⟨1, by simp [X]; nlinarith only [c1, c2]⟩
      rcases le_total x (6 / 10) with c3 | c3
      · exact ⟨2, by simp [X]; nlinarith only [c2, c3]⟩
      · exact ⟨3, by simp [X]; nlinarith only [c3, hx1]⟩
    have hby : ∃ d : Fin 3, (y - Y d) ^ 2 ≤ 1521 / 10000 := by
      have hy1 : y ≤ 117 / 100 := by nlinarith only [h, sq_nonneg x, sq_nonneg (y - 117 / 100)]
      have hy2 : -117 / 100 ≤ y := by nlinarith only [h, sq_nonneg x, sq_nonneg (y + 117 / 100)]
      rcases le_total y (-39 / 100) with c1 | c1
      · exact ⟨0, by simp [Y]; nlinarith only [hy2, c1]⟩
      rcases le_total y (39 / 100) with c2 | c2
      · exact ⟨1, by simp [Y]; nlinarith only [c1, c2]⟩
      · exact ⟨2, by simp [Y]; nlinarith only [c2, hy1]⟩
    obtain ⟨c, hc'⟩ := hbx; obtain ⟨d, hd'⟩ := hby; exact ⟨c, d, hc', hd'⟩
  obtain ⟨c, d, hc', hd'⟩ := hcover zx zy hzr
  let i : Fin 12 := ⟨c.1 + 4 * d.1, by omega⟩
  have hKi : K i 0 = X c ∧ K i 1 = Y d := by
    have hm : (c.1 + 4 * d.1) % 4 = c.1 := by omega
    have hq : (c.1 + 4 * d.1) / 4 = d.1 := by omega
    simp [K, i, hm, hq]
  have hdist : dist (p i) (L a b) ^ 2 < 1 / 4 := by
    have hp1 := parseval2 hu2 hv2 huv (dx := lx - p i 0) (dy := ly - p i 1)
    have ⟨hpx, hpy⟩ := hproj i
    have hx' : (lx - p i 0) * ux + (ly - p i 1) * uy = zx - K i 0 := by dsimp [zx]; linarith only [hpx]
    have hy' : (lx - p i 0) * vx + (ly - p i 1) * vy = zy - K i 1 := by dsimp [zy]; linarith only [hpy]
    rw [hdsq]; simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hKi.1] at hx'; rw [hKi.2] at hy'; rw [hx', hy'] at hp1
    rw [show (p i 0 - (2 * (a : ℝ) + b)) ^ 2 + (p i 1 - 7 / 4 * (b : ℝ)) ^ 2 =
      (lx - p i 0) ^ 2 + (ly - p i 1) ^ 2 by dsimp [lx, ly]; ring, ← hp1]
    linarith only [hc', hd']
  exact hpS i ⟨a, b, by nlinarith only [hdist, dist_nonneg (x := p i) (y := L a b)]⟩
