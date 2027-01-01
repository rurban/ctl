Name:           c-ctl
Version:        4.3
Release:        1%{?dist}
Summary:        C Container Template library, the C++ STL for C

# MIT: ctl/*.h
# Unlicense: ctl/bits/wyhash.h, ctl/bits/o1hash.h (from wyhash)
License:        MIT AND Unlicense
URL:            https://github.com/rurban/ctl
Source0:        %{url}/releases/download/%{version}/ctl-%{version}.tar.xz

BuildArch:      noarch

BuildRequires:  gcc
BuildRequires:  gcc-c++
BuildRequires:  make
BuildRequires:  perl-interpreter
# the u8string.h normalization backend for its test
BuildRequires:  libunistring-devel

%global _description %{expand:
CTL is a fast header-only C container template library with the
containers and algorithms of the C++ STL: vector, string, array, deque,
list, forward_list, set, map, unordered_set, unordered_map, priority_queue,
queue, stack, span, the C++23/26 flat_set, flat_map, inplace_vector and
hive, plus btree_set, swisstable, hashmap, bvector, and the Unicode
u8string and u8ident. Templates are expanded by defining T and including
the header.}

%description %_description

%package        devel
Summary:        %{summary}
Provides:       %{name}-static = %{version}-%{release}
Provides:       bundled(wyhash)

%description    devel %_description

%prep
%autosetup -n ctl-%{version}

%build
# header-only

%install
install -d %{buildroot}%{_includedir}/ctl/bits %{buildroot}%{_mandir}/man3
install -p -m 0644 ctl/*.h %{buildroot}%{_includedir}/ctl/
install -p -m 0644 ctl/bits/*.h %{buildroot}%{_includedir}/ctl/bits/
install -p -m 0644 docs/man/*.3 %{buildroot}%{_mandir}/man3/

%check
%make_build -f GNUmakefile check

%files devel
%license LICENSE
%doc README.md Changes docs/*.md docs/images
%{_includedir}/ctl/
%{_mandir}/man3/*.h.3*

%changelog
* Fri Jan 01 2027 Reini Urban <reini.urban@gmail.com> - 4.3-1
- Update to 4.3: unordered_set and unordered_map security policies 1, 4
  and 5

* Tue Dec 29 2026 Reini Urban <reini.urban@gmail.com> - 4.2-1
- Update to 4.2: O(log n) btree_set erase, O(probe run) swisstable erase,
  string and vector capacity fixes

* Sat Dec 26 2026 Reini Urban <reini.urban@gmail.com> - 4.1-1
- Initial package
