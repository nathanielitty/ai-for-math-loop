CXX ?= g++
CXXFLAGS ?= -O3 -march=native -DNDEBUG -std=c++20 -Wall -Wextra -Wpedantic
LDLIBS := -lgmpxx -lgmp
LEAN ?= lean
.PHONY: check bench clean proof contraction
atsp: src/main.cpp $(wildcard src/*.hpp)
	$(CXX) $(CXXFLAGS) $< -o $@ $(LDLIBS)
proof:
	cd proof && $(LEAN) -DwarningAsError=true -o PoolCore.olean PoolCore.lean && LEAN_PATH=. $(LEAN) -DwarningAsError=true -o Active.olean Active.lean && LEAN_PATH=. $(LEAN) -DwarningAsError=true Transfer.lean && $(LEAN) -DwarningAsError=true Schedule.lean
check: atsp
	python3 tests/check.py ./atsp
bench: atsp
	python3 bench/run.py --binary ./atsp --out run
clean:
	rm -f atsp exhaustive windows proof/PoolCore.olean proof/Active.olean
.PHONY: exhaustive
exhaustive: tests/exhaustive.cpp src/main.cpp $(wildcard src/*.hpp)
	$(CXX) $(CXXFLAGS) $< -o exhaustive $(LDLIBS)
	./exhaustive

.PHONY: windows
windows: tests/windows.cpp src/transfer.hpp src/common.hpp
	$(CXX) $(CXXFLAGS) $< -o windows $(LDLIBS)
	./windows

contraction:
	PYTHONDONTWRITEBYTECODE=1 python3 tests/contraction.py

.PHONY: theory
theory:
	PYTHONDONTWRITEBYTECODE=1 python3 tests/theory.py
